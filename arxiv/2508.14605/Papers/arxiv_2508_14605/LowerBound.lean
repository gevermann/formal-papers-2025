module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A lower bound on
   the number of bent squares", arXiv:2508.14605, https://arxiv.org/abs/2508.14605. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14605.QuadrupleBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Derangements.Finite

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm

/-!
# Asymptotic Lower Bound on the Number of Bent Functions

Formalizes the asymptotic estimates and main theorem from Section 4 of Jan Kristian Haugland,
"A lower bound on the number of bent squares" (`arXiv:2508.14605`):

- Elementary two-sided bounds on `m_n = twoRegularCount (n / 2 - 1)`:
  `twoRegularCount_le_pow` (`m_n ≤ 2^(2 * r * 2^r)`) via row-support pairs, and
  `factorial_sq_le_three_mul_pow_mul_twoRegularCount` (`(N!)^2 ≤ 3 * 2^N * m_n`) via an
  injection from `Equiv.Perm (Fin N) × derangements (Fin N)` combined with
  `factorial_le_three_mul_numDerangements`.
- Asymptotic corollaries `sigCount_logb_le` (`log₂ s_n ≤ (1/4) n 2^(n/2) (1 + O(1/n))`) and
  `twoRegularCount_logb_eq` (`log₂ m_n = (1/2) n 2^(n/2) (1 + O(1/n))`), proved unconditionally
  without external asymptotic axioms.
- Main bound `bentCount_pow_lower_bound` (`2^((n - 13) * 2^(n / 2)) ≤ bentCount n` for even
  `n ≥ 14`) and **Theorem `mainresult`** (`bentCount_logb_ge`):
  `log₂ b_n ≥ n * 2^(n / 2) * (1 + O(1 / n))` for all even `n ≥ 4`.

## Main declarations

- `Papers.arxiv_2508_14605.factorial_le_three_mul_numDerangements`,
  `Papers.arxiv_2508_14605.factorial_sq_le_three_mul_pow_mul_twoRegularCount`:
  elementary lower bound on `m_n` via permutations and derangements.
- `Papers.arxiv_2508_14605.twoRegularCount_le_pow`,
  `Papers.arxiv_2508_14605.sigCount_logb_le`,
  `Papers.arxiv_2508_14605.twoRegularCount_logb_eq`:
  asymptotic bounds on `s_n` and `m_n`.
- `Papers.arxiv_2508_14605.bentCount_pow_lower_bound`:
  explicit exponential lower bound on `b_n` for even `n ≥ 14`.
- `Papers.arxiv_2508_14605.bentCount_logb_ge`:
  main theorem (Equation `mainresult` / `lowerbound` with `c = 1`).

## Source correspondence

- `bent_squares_3.tex`, Section 1 (`L34-36`, `L39`) and
  Section 4 (`L99-116`, Eq. `mainresult`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_14605

open Finset
open scoped Nat

/-! ### Elementary Bounds on `twoRegularCount` and `sigCount` -/

section ElementaryBounds

/-- For `k ≥ 2`, `k! ≤ 3 * numDerangements k`. -/
theorem factorial_le_three_mul_numDerangements {k : ℕ} (hk : 2 ≤ k) :
    k ! ≤ 3 * numDerangements k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | n
    · omega
    · omega
    · have h2d : numDerangements 2 = 1 := by
        rw [numDerangements_add_two 0, numDerangements_zero, numDerangements_one]
      simp [h2d]
    · rcases n with _ | m
      · have h2d : numDerangements 2 = 1 := by
          rw [numDerangements_add_two 0, numDerangements_zero, numDerangements_one]
        have h3 : numDerangements 3 = 2 * (numDerangements 1 + numDerangements 2) :=
          numDerangements_add_two 1
        rw [numDerangements_one, h2d] at h3
        norm_num [Nat.factorial, h3]
      · have hd := numDerangements_add_two (m + 2)
        have h1 := ih (m + 2) (by omega) (by omega)
        have h2 := ih (m + 3) (by omega) (by omega)
        have hfac : (m + 4)! = (m + 3) * ((m + 2)! + (m + 3)!) := by
          rw [Nat.factorial_succ (m + 3), Nat.factorial_succ (m + 2)]
          ring
        calc
          (m + 4)! = (m + 3) * ((m + 2)! + (m + 3)!) := hfac
          _ ≤ (m + 3) * (3 * numDerangements (m + 2) + 3 * numDerangements (m + 3)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
          _ = 3 * ((m + 3) * (numDerangements (m + 2) + numDerangements (m + 3))) := by ring
          _ = 3 * numDerangements (m + 4) := by rw [← hd]

/-- Elementary lower bound on `m_n`: for `1 ≤ r` (`N = 2^r`), `(N!)^2 ≤ 3 * 2^N * m_n`. -/
theorem factorial_sq_le_three_mul_pow_mul_twoRegularCount {r : ℕ} (hr : 1 ≤ r) :
    ((2 ^ r)!) ^ 2 ≤ 3 * 2 ^ (2 ^ r) * twoRegularCount r := by
  classical
  let N := 2 ^ r
  have hN2 : 2 ≤ N := Nat.le_self_pow (by omega) 2
  let mkMat : Equiv.Perm (Fin N) × derangements (Fin N) →
      Matrix (Fin N) (Fin N) (ZMod 2) := fun p ↦
    Matrix.of fun i j ↦ if j = p.1 i ∨ j = (p.1 * p.2.1) i then 1 else 0
  have h2reg : ∀ p : Equiv.Perm (Fin N) × derangements (Fin N),
      IsTwoRegularBinary (mkMat p) := by
    rintro ⟨σ₁, ⟨τ, hτ⟩⟩
    have hne : ∀ i : Fin N, σ₁ i ≠ (σ₁ * τ) i := fun i hEq ↦
      hτ i (σ₁.injective hEq).symm
    refine isTwoRegularBinary_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hfilt : Finset.univ.filter (fun j : Fin N ↦ mkMat (σ₁, ⟨τ, hτ⟩) i j = 1) =
          {σ₁ i, (σ₁ * τ) i} := by
        ext j
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, mkMat, Matrix.of_apply,
          Finset.mem_insert, Finset.mem_singleton]
        split_ifs with h
        · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
        · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hj ↦ absurd hj h⟩
      rw [hfilt, Finset.card_pair (hne i)]
    · have hne_col : σ₁.symm j ≠ (σ₁ * τ).symm j := fun hEq ↦ by
        have h1 : σ₁ (σ₁.symm j) = (σ₁ * τ) ((σ₁ * τ).symm j) := by simp
        rw [← hEq] at h1
        exact hne (σ₁.symm j) h1
      have hfilt : Finset.univ.filter (fun i : Fin N ↦ mkMat (σ₁, ⟨τ, hτ⟩) i j = 1) =
          {σ₁.symm j, (σ₁ * τ).symm j} := by
        ext i
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, mkMat, Matrix.of_apply,
          Finset.mem_insert, Finset.mem_singleton]
        have heq : (j = σ₁ i ∨ j = (σ₁ * τ) i) ↔ (i = σ₁.symm j ∨ i = (σ₁ * τ).symm j) := by
          simp [Equiv.eq_symm_apply, eq_comm]
        split_ifs with h
        · exact ⟨fun _ ↦ heq.mp h, fun _ ↦ rfl⟩
        · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hi ↦ absurd (heq.mpr hi) h⟩
      rw [hfilt, Finset.card_pair hne_col]
  let enc : Equiv.Perm (Fin N) × derangements (Fin N) → twoRegularFinset r × (Fin N → Bool) :=
    fun p ↦ (⟨mkMat p, mem_twoRegularFinset_iff.mpr (h2reg p)⟩,
      fun i ↦ decide (p.1 i < (p.1 * p.2.1) i))
  have henc : Function.Injective enc := by
    rintro ⟨σ₁, ⟨τ₁, hτ₁⟩⟩ ⟨σ₂, ⟨τ₂, hτ₂⟩⟩ hEq
    have hmat : mkMat (σ₁, ⟨τ₁, hτ₁⟩) = mkMat (σ₂, ⟨τ₂, hτ₂⟩) :=
      congrArg (fun z : twoRegularFinset r × (Fin N → Bool) ↦ z.1.1) hEq
    have hbool := congrArg (fun z : twoRegularFinset r × (Fin N → Bool) ↦ z.2) hEq
    have hσ₁ : σ₁ = σ₂ := by
      ext i
      have h11 : mkMat (σ₂, ⟨τ₂, hτ₂⟩) i (σ₁ i) = 1 := by
        have h' : mkMat (σ₁, ⟨τ₁, hτ₁⟩) i (σ₁ i) = 1 := by
          change (if σ₁ i = σ₁ i ∨ σ₁ i = (σ₁ * τ₁) i then (1 : ZMod 2) else 0) = 1
          simp
        rwa [hmat] at h'
      have h12 : mkMat (σ₂, ⟨τ₂, hτ₂⟩) i ((σ₁ * τ₁) i) = 1 := by
        have h' : mkMat (σ₁, ⟨τ₁, hτ₁⟩) i ((σ₁ * τ₁) i) = 1 := by
          change (if (σ₁ * τ₁) i = σ₁ i ∨ (σ₁ * τ₁) i = (σ₁ * τ₁) i then (1 : ZMod 2) else 0) = 1
          simp
        rwa [hmat] at h'
      have hmem1 : σ₁ i = σ₂ i ∨ σ₁ i = (σ₂ * τ₂) i := by
        change (if σ₁ i = σ₂ i ∨ σ₁ i = (σ₂ * τ₂) i then (1 : ZMod 2) else 0) = 1 at h11
        split_ifs at h11 with h
        · exact h
        · exact absurd h11 (by decide)
      have hmem2 : (σ₁ * τ₁) i = σ₂ i ∨ (σ₁ * τ₁) i = (σ₂ * τ₂) i := by
        change (if (σ₁ * τ₁) i = σ₂ i ∨ (σ₁ * τ₁) i = (σ₂ * τ₂) i
          then (1 : ZMod 2) else 0) = 1 at h12
        split_ifs at h12 with h
        · exact h
        · exact absurd h12 (by decide)
      have hne1 : σ₁ i ≠ (σ₁ * τ₁) i := fun h ↦ hτ₁ i (σ₁.injective h).symm
      have hne2 : σ₂ i ≠ (σ₂ * τ₂) i := fun h ↦ hτ₂ i (σ₂.injective h).symm
      have hb : decide (σ₁ i < (σ₁ * τ₁) i) = decide (σ₂ i < (σ₂ * τ₂) i) := congrFun hbool i
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · have hb1 : decide (σ₁ i < (σ₁ * τ₁) i) = true := decide_eq_true hlt1
        rw [hb1] at hb
        have hlt2 : σ₂ i < (σ₂ * τ₂) i := of_decide_eq_true hb.symm
        rcases hmem1 with h | h
        · exact congrArg Fin.val h
        · rcases hmem2 with h' | h'
          · exfalso
            have hv1 : (σ₁ i).val < ((σ₁ * τ₁) i).val := hlt1
            have hv2 : (σ₂ i).val < ((σ₂ * τ₂) i).val := hlt2
            have hv3 := congrArg Fin.val h
            have hv4 := congrArg Fin.val h'
            omega
          · exfalso
            exact hne1 (h.trans h'.symm)
      · have hb1 : decide (σ₁ i < (σ₁ * τ₁) i) = false := decide_eq_false hgt1.not_gt
        rw [hb1] at hb
        have hle2 : (σ₂ * τ₂) i ≤ σ₂ i := Nat.le_of_not_lt (of_decide_eq_false hb.symm)
        have hgt2 : (σ₂ * τ₂) i < σ₂ i := lt_of_le_of_ne hle2 hne2.symm
        rcases hmem1 with h | h
        · exact congrArg Fin.val h
        · rcases hmem2 with h' | h'
          · exfalso
            have hv1 : ((σ₁ * τ₁) i).val < (σ₁ i).val := hgt1
            have hv2 : ((σ₂ * τ₂) i).val < (σ₂ i).val := hgt2
            have hv3 := congrArg Fin.val h
            have hv4 := congrArg Fin.val h'
            omega
          · exfalso
            exact hne1 (h.trans h'.symm)
    subst hσ₁
    have hτ : τ₁ = τ₂ := by
      ext i
      have h12 : mkMat (σ₁, ⟨τ₂, hτ₂⟩) i ((σ₁ * τ₁) i) = 1 := by
        have h' : mkMat (σ₁, ⟨τ₁, hτ₁⟩) i ((σ₁ * τ₁) i) = 1 := by
          change (if (σ₁ * τ₁) i = σ₁ i ∨ (σ₁ * τ₁) i = (σ₁ * τ₁) i then (1 : ZMod 2) else 0) = 1
          simp
        rwa [hmat] at h'
      have hmem2 : (σ₁ * τ₁) i = σ₁ i ∨ (σ₁ * τ₁) i = (σ₁ * τ₂) i := by
        change (if (σ₁ * τ₁) i = σ₁ i ∨ (σ₁ * τ₁) i = (σ₁ * τ₂) i
          then (1 : ZMod 2) else 0) = 1 at h12
        split_ifs at h12 with h
        · exact h
        · exact absurd h12 (by decide)
      rcases hmem2 with h | h
      · exact absurd (σ₁.injective h) (hτ₁ i)
      · exact congrArg Fin.val (σ₁.injective h)
    subst hτ
    rfl
  have hcard := Fintype.card_le_of_injective enc henc
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    card_derangements_fin_eq_numDerangements, Fintype.card_prod, Fintype.card_coe,
    ← twoRegularCount_def, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  calc
    N ! ^ 2 = N ! * N ! := sq _
    _ ≤ N ! * (3 * numDerangements N) :=
        Nat.mul_le_mul_left _ (factorial_le_three_mul_numDerangements hN2)
    _ = 3 * (N ! * numDerangements N) := by ring
    _ ≤ 3 * (twoRegularCount r * 2 ^ N) := Nat.mul_le_mul_left 3 hcard
    _ = 3 * 2 ^ N * twoRegularCount r := by ring

/-- Upper bound `twoRegularCount r ≤ 2 ^ (2 * r * 2 ^ r)` from row-support pairs. -/
theorem twoRegularCount_le_pow (r : ℕ) : twoRegularCount r ≤ 2 ^ (2 * r * 2 ^ r) := by
  classical
  let N := 2 ^ r
  have hrow : ∀ A : twoRegularFinset r, ∀ i : Fin N,
      (Finset.univ.filter fun j : Fin N ↦ A.1 i j = 1).Nonempty := fun A i ↦
    Finset.card_pos.mp
      (by rw [(isTwoRegularBinary_iff.mp (mem_twoRegularFinset_iff.mp A.2)).1 i]; decide)
  let ψ : twoRegularFinset r → (Fin N → Fin N × Fin N) := fun A i ↦
    ((Finset.univ.filter fun j : Fin N ↦ A.1 i j = 1).min' (hrow A i),
     (Finset.univ.filter fun j : Fin N ↦ A.1 i j = 1).max' (hrow A i))
  have hψ : Function.Injective ψ := by
    intro A₁ A₂ hEq
    apply Subtype.ext
    ext i j
    have hA₁ := isTwoRegularBinary_iff.mp (mem_twoRegularFinset_iff.mp A₁.2)
    have hA₂ := isTwoRegularBinary_iff.mp (mem_twoRegularFinset_iff.mp A₂.2)
    let S₁ := Finset.univ.filter fun k : Fin N ↦ A₁.1 i k = 1
    let S₂ := Finset.univ.filter fun k : Fin N ↦ A₂.1 i k = 1
    have hlt₁ : S₁.min' (hrow A₁ i) < S₁.max' (hrow A₁ i) :=
      Finset.min'_lt_max'_of_card (s := S₁) (by rw [show S₁.card = 2 from hA₁.1 i]; decide)
    have hlt₂ : S₂.min' (hrow A₂ i) < S₂.max' (hrow A₂ i) :=
      Finset.min'_lt_max'_of_card (s := S₂) (by rw [show S₂.card = 2 from hA₂.1 i]; decide)
    have hS₁ : S₁ = {S₁.min' (hrow A₁ i), S₁.max' (hrow A₁ i)} := by
      refine (Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.min'_mem _ _
        · exact Finset.max'_mem _ _
      · rw [Finset.card_pair hlt₁.ne, hA₁.1 i]
    have hS₂ : S₂ = {S₂.min' (hrow A₂ i), S₂.max' (hrow A₂ i)} := by
      refine (Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.min'_mem _ _
        · exact Finset.max'_mem _ _
      · rw [Finset.card_pair hlt₂.ne, hA₂.1 i]
    have hpair := congrFun hEq i
    have hmin : S₁.min' (hrow A₁ i) = S₂.min' (hrow A₂ i) := congrArg Prod.fst hpair
    have hmax : S₁.max' (hrow A₁ i) = S₂.max' (hrow A₂ i) := congrArg Prod.snd hpair
    have hSeq : S₁ = S₂ := by rw [hS₁, hS₂, hmin, hmax]
    have h1 : A₁.1 i j = 1 ↔ A₂.1 i j = 1 := by
      have hm := congrArg (fun S : Finset (Fin N) ↦ j ∈ S) hSeq
      simpa [S₁, S₂] using eq_iff_iff.mp hm
    have hz1 : A₁.1 i j = 0 ∨ A₁.1 i j = 1 := by
      generalize A₁.1 i j = z; fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hz2 : A₂.1 i j = 0 ∨ A₂.1 i j = 1 := by
      generalize A₂.1 i j = z; fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hz1 with ha | ha <;> rcases hz2 with hb | hb
    · rw [ha, hb]
    · exact absurd (h1.mpr hb) (by rw [ha]; decide)
    · exact absurd (h1.mp ha) (by rw [hb]; decide)
    · rw [ha, hb]
  have hle := Fintype.card_le_of_injective ψ hψ
  rw [Fintype.card_coe, ← twoRegularCount_def, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin] at hle
  calc
    twoRegularCount r ≤ (N * N) ^ N := hle
    _ = ((2 : ℕ) ^ (2 * r)) ^ N := by
        congr 1
        rw [show 2 * r = r + r by ring, pow_add]
    _ = 2 ^ (2 * r * N) := by rw [← pow_mul]

/-- For every `N`, `N ^ N ≤ 3 ^ N * N !`. -/
theorem pow_self_le_three_pow_mul_factorial (N : ℕ) : N ^ N ≤ 3 ^ N * N ! := by
  have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have heN : Real.exp (N : ℝ) ≤ (3 : ℝ) ^ N := by
    have hpow : Real.exp (N : ℝ) = (Real.exp 1) ^ N := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, Real.exp_add, ih, pow_succ]
    rw [hpow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he3 N
  have hdiv := Real.pow_div_factorial_le_exp (x := (N : ℝ)) (Nat.cast_nonneg N) N
  have hfac_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hreal : ((N ^ N : ℕ) : ℝ) ≤ ((3 ^ N * N ! : ℕ) : ℝ) := by
    push_cast
    rw [div_le_iff₀ hfac_pos] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right heN hfac_pos.le)
  exact_mod_cast hreal

/-- Lower bound `2 ^ (2 * r * 2^r) ≤ 2 ^ (5 * 2^r + 2) * twoRegularCount r` for `1 ≤ r`. -/
theorem two_pow_mul_le_two_pow_mul_twoRegularCount {r : ℕ} (hr : 1 ≤ r) :
    2 ^ (2 * r * 2 ^ r) ≤ 2 ^ (5 * 2 ^ r + 2) * twoRegularCount r := by
  let N := 2 ^ r
  have hN : N ^ N ≤ 3 ^ N * N ! := pow_self_le_three_pow_mul_factorial N
  have h3le4 : 3 ≤ 4 := by decide
  calc
    2 ^ (2 * r * N) = (N ^ N) ^ 2 := by
        dsimp [N]
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    _ ≤ (3 ^ N * N !) ^ 2 := Nat.pow_le_pow_left hN 2
    _ = 3 ^ (2 * N) * (N !) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm N 2]
    _ ≤ 3 ^ (2 * N) * (3 * 2 ^ N * twoRegularCount r) :=
        Nat.mul_le_mul_left _ (factorial_sq_le_three_mul_pow_mul_twoRegularCount hr)
    _ = 3 ^ (2 * N + 1) * 2 ^ N * twoRegularCount r := by ring
    _ ≤ 4 ^ (2 * N + 1) * 2 ^ N * twoRegularCount r := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
        exact Nat.pow_le_pow_left h3le4 (2 * N + 1)
    _ = 2 ^ (5 * N + 2) * twoRegularCount r := by
        rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
        congr 2
        ring

/-- For `1 ≤ r`, `twoRegularCount r` is positive (`1 ≤ twoRegularCount r`). -/
theorem twoRegularCount_pos {r : ℕ} (hr : 1 ≤ r) : 0 < twoRegularCount r := by
  rw [twoRegularCount_def, Finset.card_pos]
  exact ⟨twoBlockDiag r, mem_twoRegularFinset_iff.mpr (twoBlockDiag_isTwoRegularBinary hr)⟩

end ElementaryBounds

/-! ### Asymptotic Bounds on `s_n`, `m_n`, and Main Theorem `mainresult` -/

section AsymptoticBounds

private lemma isBigO_neg_const_div (C : ℝ) (hC : 0 ≤ C) :
    (fun n : ℕ ↦ -C / (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_neg, abs_of_nonneg hC,
    abs_one]
  ring_nf
  rw [mul_comm]

/-- Asymptotic upper bound on the number of signatures:
`log₂ s_n ≤ (1/4) n 2^(n/2) (1 + O(1/n))` for all even `n ≥ 4`. -/
theorem sigCount_logb_le :
    ∃ e : ℕ → ℝ, e =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n) ∧
      ∀ n : ℕ, Even n → 4 ≤ n →
        Real.logb 2 (sigCount (n / 2 - 1)) ≤
          (1 / 4 : ℝ) * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) * (1 + e n) := by
  refine ⟨fun n ↦ -(2 : ℝ) / n, isBigO_neg_const_div 2 (by norm_num), fun n hn4 hn ↦ ?_⟩
  rcases hn4 with ⟨m, rfl⟩
  have hm : 2 ≤ m := by omega
  let r := m - 1
  have hr : 1 ≤ r := by omega
  have hm_eq : m + m = 2 * m := by ring
  rw [hm_eq, show (2 * m) / 2 - 1 = r by omega]
  have hsig_le : sigCount r ≤ 2 ^ (r * 2 ^ r) := by
    have hs := sigCount_le r
    have hN : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hsub : 2 ^ r - 1 ≤ 2 ^ r := Nat.sub_le _ _
    calc
      sigCount r ≤ (2 ^ r - 1) ^ (2 ^ r - 1) := hs
      _ ≤ (2 ^ r) ^ (2 ^ r - 1) := Nat.pow_le_pow_left hsub _
      _ ≤ (2 ^ r) ^ (2 ^ r) := Nat.pow_le_pow_right hN hsub
      _ = 2 ^ (r * 2 ^ r) := by rw [← pow_mul]
  have hsig_pos : (0 : ℝ) < (sigCount r : ℝ) := Nat.cast_pos.mpr (sigCount_pos hr)
  have hle_r : ((sigCount r : ℝ)) ≤ (2 : ℝ) ^ (r * 2 ^ r) := by exact_mod_cast hsig_le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsig_pos hle_r
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  refine hlog.trans_eq ?_
  have hr_cast : (r : ℝ) = (m : ℝ) - 1 := by
    rw [show r = m - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]
  have h2m : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m := by
    rw [show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h2r : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ r := by
    rw [show m = r + 1 by omega, pow_succ']
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  rw [h2m, h2r]
  push_cast
  rw [hr_cast]
  field_simp
  ring

/-- Asymptotic estimate on `m_n` matching Section 4:
`log₂ m_n = (1/2) n 2^(n/2) (1 + O(1/n))` for all even `n ≥ 4`. -/
theorem twoRegularCount_logb_eq :
    ∃ e : ℕ → ℝ, e =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n) ∧
      ∀ n : ℕ, Even n → 4 ≤ n →
        Real.logb 2 (twoRegularCount (n / 2 - 1)) =
          (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) * (1 + e n) := by
  let L : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)
  let e : ℕ → ℝ := fun n ↦
    if Even n ∧ 4 ≤ n then Real.logb 2 (twoRegularCount (n / 2 - 1)) / L n - 1 else 0
  refine ⟨e, ?_, fun n hne hn4 ↦ ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨9, Filter.Eventually.of_forall fun n ↦ ?_⟩
    dsimp [e]
    split_ifs with hcond
    · rcases hcond with ⟨⟨m, rfl⟩, hn4⟩
      have hm : 2 ≤ m := by omega
      let r := m - 1
      have hr : 1 ≤ r := by omega
      have h2m_eq : m + m = 2 * m := by ring
      have hr_eq : (m + m) / 2 - 1 = r := by omega
      have hLpos : 0 < L (m + m) := by
        dsimp [L]
        positivity
      have hm_pos : (0 : ℝ) < (twoRegularCount r : ℝ) :=
        Nat.cast_pos.mpr (twoRegularCount_pos hr)
      have hup_nat := twoRegularCount_le_pow r
      have hup_real : (twoRegularCount r : ℝ) ≤ (2 : ℝ) ^ (2 * r * 2 ^ r) := by
        exact_mod_cast hup_nat
      have hup_log := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm_pos hup_real
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hup_log
      have hlo_nat := two_pow_mul_le_two_pow_mul_twoRegularCount hr
      have hlo_real : ((2 : ℝ) ^ (2 * r * 2 ^ r)) ≤
          (2 : ℝ) ^ (5 * 2 ^ r + 2) * (twoRegularCount r : ℝ) := by
        exact_mod_cast hlo_nat
      have hlo_log := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlo_real
      rw [Real.logb_mul (by positivity) hm_pos.ne', Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, mul_one] at hlo_log
      have h2m_rpow : (2 : ℝ) ^ (((m + m : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m := by
        rw [show ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
      have h2r : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ r := by
        rw [show m = r + 1 by omega, pow_succ']
      have hL_val : L (m + m) = (m : ℝ) * 2 * (2 : ℝ) ^ r := by
        dsimp [L]
        rw [h2m_rpow, h2r]
        push_cast
        ring
      have hr_cast : (r : ℝ) = (m : ℝ) - 1 := by
        rw [show r = m - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2r_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
        have : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
        exact_mod_cast this
      have h_upper_bound : Real.logb 2 (twoRegularCount r) ≤ L (m + m) := by
        rw [hL_val]
        refine hup_log.trans ?_
        push_cast
        rw [hr_cast]
        nlinarith
      have h_lower_bound :
          L (m + m) * (1 - 9 / ((m + m : ℕ) : ℝ)) ≤ Real.logb 2 (twoRegularCount r) := by
        rw [hL_val]
        have h1 : ((m : ℝ) * 2 * (2 : ℝ) ^ r) * (1 - 9 / ((m + m : ℕ) : ℝ)) =
            (2 * (m : ℝ) - 9) * (2 : ℝ) ^ r := by
          push_cast
          field_simp
          ring
        rw [h1]
        have h2 : (2 * (m : ℝ) - 9) * (2 : ℝ) ^ r ≤
            ((2 * r * 2 ^ r : ℕ) : ℝ) - ((5 * 2 ^ r + 2 : ℕ) : ℝ) := by
          push_cast
          rw [hr_cast]
          nlinarith
        linarith
      rw [hr_eq, abs_div, abs_one]
      have h_div_le : Real.logb 2 (twoRegularCount r) / L (m + m) - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hLpos]
        exact h_upper_bound
      have h_div_ge : -9 / ((m + m : ℕ) : ℝ) ≤
          Real.logb 2 (twoRegularCount r) / L (m + m) - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hLpos]
        refine le_trans ?_ h_lower_bound
        ring_nf
        rfl
      rw [abs_of_nonpos h_div_le]
      have hm_abs : |((m + m : ℕ) : ℝ)| = ((m + m : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [hm_abs]
      linarith [show (9 : ℝ) * (1 / ((m + m : ℕ) : ℝ)) = -(-9 / ((m + m : ℕ) : ℝ)) by ring]
    · simp
  · dsimp [e]
    simp only [hne, hn4, and_self, ↓reduceIte]
    have hLne : L n ≠ 0 := by
      dsimp [L]
      positivity
    change Real.logb 2 (twoRegularCount (n / 2 - 1)) = L n * (1 + (Real.logb 2 _ / L n - 1))
    field_simp
    ring

/-- Explicit exponential lower bound on `bentCount n` for all even `n ≥ 14`:
`2 ^ ((n - 13) * 2 ^ (n / 2)) ≤ bentCount n`. -/
theorem bentCount_pow_lower_bound {n : ℕ} (hn_even : Even n) (hn14 : 14 ≤ n) :
    2 ^ ((n - 13) * 2 ^ (n / 2)) ≤ bentCount n := by
  rcases hn_even with ⟨m, rfl⟩
  have hm : 7 ≤ m := by omega
  let r := m - 1
  have hr : 6 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  let N := 2 ^ r
  have hm_eq : m + m = 2 * m := by ring
  have h2r_eq : 2 * (r + 1) = m + m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  have h2m : 2 ^ m = 2 * N := by
    dsimp [N]
    rw [show m = r + 1 by omega, pow_succ']
  have hsig_le : sigCount r ≤ 2 ^ (r * N) := by
    have hs := sigCount_le r
    have hN1 : 1 ≤ N := Nat.one_le_pow r 2 (by decide)
    have hsub : N - 1 ≤ N := Nat.sub_le _ _
    calc
      sigCount r ≤ (N - 1) ^ (N - 1) := hs
      _ ≤ N ^ (N - 1) := Nat.pow_le_pow_left hsub _
      _ ≤ N ^ N := Nat.pow_le_pow_right hN1 hsub
      _ = 2 ^ (r * N) := by dsimp [N]; rw [← pow_mul]
  have htwo := Nat.pow_le_pow_left (two_pow_mul_le_two_pow_mul_twoRegularCount hr1) 4
  have hspec := bentCount_mul_sigCount_pow_four_ge r
  rw [h2r_eq] at hspec
  have hmul : 2 ^ (8 * r * N + 5) ≤ 2 ^ (4 * r * N + 20 * N + 8) * bentCount (m + m) := by
    calc
      2 ^ (8 * r * N + 5) = 32 * (2 ^ (2 * r * N)) ^ 4 := by
          rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 32 * (2 ^ (5 * N + 2) * twoRegularCount r) ^ 4 := Nat.mul_le_mul_left 32 htwo
      _ = 2 ^ (20 * N + 8) * (32 * (twoRegularCount r) ^ 4) := by
          rw [mul_pow, ← pow_mul]
          ring
      _ ≤ 2 ^ (20 * N + 8) * ((sigCount r) ^ 4 * bentCount (m + m)) :=
          Nat.mul_le_mul_left _ hspec
      _ ≤ 2 ^ (20 * N + 8) * ((2 ^ (r * N)) ^ 4 * bentCount (m + m)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsig_le 4))
      _ = 2 ^ (4 * r * N + 20 * N + 8) * bentCount (m + m) := by
          rw [← pow_mul, ← mul_assoc, ← pow_add]
          congr 2
          ring
  have hN64 : 64 ≤ N := by
    have : 2 ^ 6 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    simpa [N] using this
  have hexp_ge : 4 * r * N + 20 * N + 8 + ((m + m - 13) * 2 ^ ((m + m) / 2)) ≤ 8 * r * N + 5 := by
    rw [hhalf, h2m]
    have hmul_eq : (m + m - 13) * (2 * N) = (4 * r - 22) * N := by
      have : m + m - 13 = 2 * r - 11 := by omega
      rw [this]
      have hr2 : 11 ≤ 2 * r := by omega
      calc
        (2 * r - 11) * (2 * N) = (2 * (2 * r - 11)) * N := by ring
        _ = (4 * r - 22) * N := by congr 1; omega
    rw [hmul_eq]
    have hadd_eq : 4 * r * N + 20 * N + 8 + (4 * r - 22) * N =
        (8 * r - 2) * N + 8 := by
      have h4r : 22 ≤ 4 * r := by omega
      calc
        4 * r * N + 20 * N + 8 + (4 * r - 22) * N
            = (4 * r + 20 + (4 * r - 22)) * N + 8 := by ring
        _ = (8 * r - 2) * N + 8 := by congr 2; omega
    rw [hadd_eq]
    have h8r : 2 ≤ 8 * r := by omega
    have h8rN : (8 * r - 2) * N + 2 * N = 8 * r * N := by
      rw [← add_mul, Nat.sub_add_cancel h8r]
    nlinarith
  have hmul2 : 2 ^ (4 * r * N + 20 * N + 8) * 2 ^ ((m + m - 13) * 2 ^ ((m + m) / 2)) ≤
      2 ^ (4 * r * N + 20 * N + 8) * bentCount (m + m) := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) hexp_ge).trans hmul
  exact Nat.le_of_mul_le_mul_left hmul2 (by positivity)

/-- **Theorem `mainresult`** (Equation `lowerbound` with `c = 1`):
for all even `n ≥ 4`, `log₂ b_n ≥ n * 2^(n / 2) * (1 + O(1 / n))`. -/
theorem bentCount_logb_ge :
    ∃ e : ℕ → ℝ, e =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n) ∧
      ∀ n : ℕ, Even n → 4 ≤ n →
        (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) * (1 + e n) ≤ Real.logb 2 (bentCount n) := by
  refine ⟨fun n ↦ -(13 : ℝ) / n, isBigO_neg_const_div 13 (by norm_num), fun n hn_even hn4 ↦ ?_⟩
  by_cases hn14 : 14 ≤ n
  · have hpow_nat := bentCount_pow_lower_bound hn_even hn14
    have hpow_real : ((2 : ℝ) ^ ((n - 13) * 2 ^ (n / 2))) ≤ (bentCount n : ℝ) := by
      exact_mod_cast hpow_nat
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_real
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    refine le_trans ?_ hlog
    rcases hn_even with ⟨m, rfl⟩
    have hhalf : (m + m) / 2 = m := by omega
    have h2r : (2 : ℝ) ^ (((m + m : ℕ) : ℝ) / 2) = (2 : ℝ) ^ ((m + m) / 2) := by
      rw [hhalf, show ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hne0 : ((m + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h2r, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring_nf
    rfl
  · rcases hn_even with ⟨m, rfl⟩
    have hm_pos : 1 ≤ bentCount (2 * m) := by
      have h1 : 1 ≤ 2 ^ (2 ^ m) * (2 ^ m)! :=
        Nat.mul_pos (by positivity) (Nat.factorial_pos _)
      exact h1.trans (pow_mul_factorial_le_bentCount m)
    rw [show m + m = 2 * m by ring]
    have hlog_nonneg : 0 ≤ Real.logb 2 (bentCount (2 * m)) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hm_pos)
    have hneg : 1 + -(13 : ℝ) / ((2 * m : ℕ) : ℝ) ≤ 0 := by
      have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle12 : ((2 * m : ℕ) : ℝ) ≤ 13 := by exact_mod_cast (by omega : 2 * m ≤ 13)
      rw [neg_div, ← sub_eq_add_neg, sub_nonpos, le_div_iff₀ hpos]
      linarith
    have hlhs : ((2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) *
        (1 + -(13 : ℝ) / ((2 * m : ℕ) : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    exact hlhs.trans hlog_nonneg

end AsymptoticBounds

end Papers.arxiv_2508_14605
