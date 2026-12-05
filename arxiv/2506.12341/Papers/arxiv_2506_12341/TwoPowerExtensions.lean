module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12341.PrimePowerExtensions

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Socle Extensions of Trivial Cyclic Two-Power Cycle Sets (Sections 4.3 and 4.4)

Classification of admissible extension actions $\blackdiamond$ (with $\Yleft = 0$) and explicit
computation of $\mathrm{Ho}^2_{\blackdiamond}(H, I)$ (group isomorphisms, complete irredundant
families of $2$-cocycle representatives $(\alpha_\gamma, -f_{\mathfrak{f}_0})$, and closed-form
action and cocycle evaluations) for $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/2^\eta\mathbb{Z})$
and $I = \mathbb{Z}/2^r\mathbb{Z}$ with $r \ge 3$ in the regimes:
- **Section 4.3**: $3 \le r \le \eta + 1$.
- **Section 4.4**: $1 \le \eta$ and $r > \eta + 1$, including the simplified formulas of the final
  remark for $a = -1 - 2^{r-\eta} k$ ($k \ne 0$, $r + u \ge 2\eta$) and the counterexample to the
  unamended action print.

## Main declarations

- **Unified negative-one action (`a = -1`)**:
  `cohomologyH2TwoPowNegOneEquiv`, `two_pow_neg_one_spec`.
- **Section 4.3 (`3 ≤ r ≤ η + 1`)**:
  `exists_unique_action_two_pow_le_succ`, `two_pow_le_succ_one_spec`,
  `cohomologyH2TwoPowLePosNeZeroEquiv`, `cohomologyH2TwoPowEqSuccPosNeZeroEquiv`,
  `two_pow_le_succ_pos_ne_zero_spec`, `cohomologyH2TwoPowLeSuccNegNeZeroEquiv`,
  `two_pow_le_succ_neg_ne_zero_spec`, `two_pow_extensions_le_succ`.
- **Section 4.4 (`1 ≤ η`, `η + 1 < r`) and final remark**:
  `exists_unique_action_two_pow_gt_succ`, `cohomologyH2TwoPowGtSuccPosLtEquiv`,
  `two_pow_gt_succ_pos_lt_spec`, `cohomologyH2TwoPowGtSuccPosGeEquiv`,
  `two_pow_gt_succ_pos_ge_spec`, `cohomologyH2TwoPowGtSuccNegEvenEquiv`,
  `cohomologyH2TwoPowGtSuccNegOddEquiv`, `two_pow_gt_succ_neg_ne_zero_spec`,
  `two_pow_extensions_gt_succ`, `two_pow_gt_succ_neg_ge_simplified`,
  `remark44ActionPaperRaw`, `exists_counterexample_remark44ActionPaperRaw`.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`:
- Section 4.3, Proposition `\label{prop 3.12}` (lines 1734–1817):
  `exists_unique_action_two_pow_le_succ`, `two_pow_le_succ_one_spec`, `two_pow_neg_one_spec`,
  `two_pow_le_succ_pos_ne_zero_spec`, `two_pow_le_succ_neg_ne_zero_spec`,
  `two_pow_extensions_le_succ`.
- Section 4.4, unlabelled Proposition and Remark (lines 1819–1938):
  `exists_unique_action_two_pow_gt_succ`, `two_pow_gt_succ_pos_lt_spec`,
  `two_pow_gt_succ_pos_ge_spec`, `two_pow_gt_succ_neg_ne_zero_spec`,
  `two_pow_extensions_gt_succ`, `two_pow_gt_succ_neg_ge_simplified`.

## Formalization Notes

- **Section 4.4 convention `\mathds{N} = {1, 2, ...}`**: in Section 4.4 (`r > η + 1`), `1 ≤ η` is
  essential for the negative-branch cases `a = -1` and `a = -1 - 2^{r-\eta} k` (when `η = 0`,
  $H = \mathbb{Z}_1$ has trivial cohomology of size $1$, whereas those cases have size $4$ and use
  $2^{\eta - 1}$).
- **Section 4.4 proof typos (lines 1887, 1893, 1903)**: line 1887 writes $2^\eta s s' = 1$ for
  $2^\eta s s' = 2^\eta$ and chooses $s' s \equiv 1 \pmod{2^{r-\eta}}$ (choosing
  $s' s \equiv 1 \pmod{2^r}$ yields both $c(A - 1) = 2^\eta$ and $c \cdot 2^{r-\eta} s z_2 =
  2^{\eta - u} z_2$); lines 1887 and 1903 split at $r + u \le 2\eta$ vs $r + u > 2\eta$ whereas the
  statement splits at $r + u < 2\eta$ vs $r + u \ge 2\eta$ (Case (b) with $c = s$ validates the
  statement at $r + u = 2\eta$); line 1893 prints `\le` for `\ge` three times.
- **Section 4.4, final Remark (line 1936)**: when $a = -1 - 2^{r-\eta} k$ ($k \ne 0$,
  $r + u \ge 2\eta$), line 1936 prints $h \blackdiamond y = (-1)^h (1 + 2^{r-\eta} k) y$, omitting
  the factor $h$ multiplying $2^{r-\eta} k$. At $\eta = 2, r = 4, k = 2$ ($u = 1, s = 1,
  r + u = 5 \ge 4$), $h = 2 \in \mathbb{Z}_4$, $y = 1 \in \mathbb{Z}_{16}$, the actual action is
  $7^2 \cdot 1 = 1$ while `remark44ActionPaperRaw` gives $9$
  (`exists_counterexample_remark44ActionPaperRaw`). Both the repaired action formula
  $h \blackdiamond y = (-1)^h (1 + 2^{r-\eta} k h) y$ and the printed cocycle formula for
  $f_{\mathfrak{f}_0}$ hold (`two_pow_gt_succ_neg_ge_simplified`).
-/

public section

namespace Papers.arxiv_2506_12341

/-! ### 1. Shared two-power parity helpers and unified `a = -1` classification -/

section SharedTwoPowHelpers

private lemma int_two_not_dvd_one_sub_two_pow_mul {e : ℕ} (he : 1 ≤ e) (s : ℕ) :
    ¬ (2 : ℤ) ∣ (1 - (2 : ℤ) ^ e * (s : ℤ)) := by
  rintro ⟨q, hq⟩
  set w : ℤ := (2 : ℤ) ^ (e - 1) * (s : ℤ)
  have hpow : (2 : ℤ) ^ e * (s : ℤ) = 2 * w := by
    dsimp only [w]; conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    ring
  rw [hpow] at hq
  omega

private lemma int_two_not_dvd_mul_one_sub_two_pow {e s : ℕ} (he : 1 ≤ e) (hs : ¬ 2 ∣ s) :
    ¬ (2 : ℤ) ∣ ((s : ℤ) * (1 - (2 : ℤ) ^ e * (s : ℤ))) := by
  rintro ⟨q, hq⟩
  set qs : ℕ := s / 2
  have hs_odd : (s : ℤ) = 2 * qs + 1 := by dsimp only [qs]; omega
  set w : ℤ := (2 : ℤ) ^ (e - 1) * (s : ℤ)
  have hpow : (2 : ℤ) ^ e * (s : ℤ) = 2 * w := by
    dsimp only [w]; conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    ring
  set m : ℤ := (qs : ℤ) - w - 2 * (qs : ℤ) * w
  have hexp : (s : ℤ) * (1 - (2 : ℤ) ^ e * (s : ℤ)) = 2 * m + 1 := by
    dsimp only [m]; rw [hpow, hs_odd]; ring
  rw [hexp] at hq
  omega

private lemma int_two_not_dvd_neg_one_sub_two_pow_mul {e : ℕ} (he : 1 ≤ e) (k : ℕ) :
    ¬ (2 : ℤ) ∣ (-1 - (2 : ℤ) ^ e * (k : ℤ)) := by
  rintro ⟨q, hq⟩
  set w : ℤ := (2 : ℤ) ^ (e - 1) * (k : ℤ)
  have hpow : (2 : ℤ) ^ e * (k : ℤ) = 2 * w := by
    dsimp only [w]; conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    ring
  rw [hpow] at hq
  omega

private lemma neg_branch_zero_norm_data {η r : ℕ} (hη : 1 ≤ η) (hr : 1 ≤ r)
    {a : ZMod (2 ^ r)} {w : ℤ}
    (hc_mul : ((-(2 : ℤ) ^ (η - 1) : ℤ) : ZMod (2 ^ r)) * (a - 1) =
      ((2 ^ η : ℕ) : ZMod (2 ^ r)))
    (hodd : ¬ (2 : ℤ) ∣ w)
    (hasub : a - 1 = (2 : ZMod (2 ^ r)) ^ 1 * (w : ZMod (2 ^ r)))
    (hsum0 : ∑ j ∈ Finset.range (2 ^ η), a ^ j = 0)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ((-(2 : ℤ) ^ (η - 1)) • (cyclicTrivialEnd hAct - 1) =
        (2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r)))) ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ r))) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - 1))).range ∧
      (normEnd (cyclicTrivialEnd hAct) (2 ^ η) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - r))).range ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ r))) : ZMod (2 ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (r - 1)))).range := by
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  obtain ⟨hk₁, hrng⟩ := sub_one_ker_and_range_primePow Nat.prime_two hη hr hodd hasub hbd hAct
  have hN : (normEnd (cyclicTrivialEnd hAct) (2 ^ η) : ZMod (2 ^ r) →+ _) =
      AddMonoidHom.mulLeft 0 := by
    rw [normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct, hsum0]
  exact ⟨zsmul_sub_one_eq_nsmul_one_of_eq ha hbd hAct hc_mul,
    hk₁, hN ▸ ker_mulLeft_zero_eq_range_pow_zero 2 r, hrng⟩

private noncomputable def negBranchZeroNormEquiv {η r : ℕ} (hη : 1 ≤ η) (hr : 1 ≤ r)
    {a : ZMod (2 ^ r)} {w : ℤ}
    (hc_mul : ((-(2 : ℤ) ^ (η - 1) : ℤ) : ZMod (2 ^ r)) * (a - 1) =
      ((2 ^ η : ℕ) : ZMod (2 ^ r)))
    (hodd : ¬ (2 : ℤ) ∣ w)
    (hasub : a - 1 = (2 : ZMod (2 ^ r)) ^ 1 * (w : ZMod (2 ^ r)))
    (hsum0 : ∑ j ∈ Finset.range (2 ^ η), a ^ j = 0)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ZMod 2 × ZMod 2 ≃+ CohomologyH2Socle hAct :=
  let d := neg_branch_zero_norm_data hη hr hc_mul hodd hasub hsum0 hbd hAct
  cyclicCaseACohomEquiv (p := 2) (k₁ := 1) (k₂ := 1) (m := r - 1) (n := r)
    Nat.prime_two (two_le_prime_pow Nat.prime_two hη) hAct d.1 d.2.1 d.2.2.1 d.2.2.2
    hr (Nat.sub_le r 1) le_rfl 1 (by decide) (by omega)

private lemma neg_branch_zero_norm_param {η r : ℕ} (hη : 1 ≤ η) (hr : 1 ≤ r)
    {a : ZMod (2 ^ r)} {w : ℤ}
    (hc_mul : ((-(2 : ℤ) ^ (η - 1) : ℤ) : ZMod (2 ^ r)) * (a - 1) =
      ((2 ^ η : ℕ) : ZMod (2 ^ r)))
    (hodd : ¬ (2 : ℤ) ∣ w)
    (hasub : a - 1 = (2 : ZMod (2 ^ r)) ^ 1 * (w : ZMod (2 ^ r)))
    (hsum0 : ∑ j ∈ Finset.range (2 ^ η), a ^ j = 0)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct 2 2
      (fun z₁ z₂ ↦
        (((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)) - ((2 ^ (η - 1) * z₂ : ℕ) : ZMod (2 ^ r)),
          (z₂ : ZMod (2 ^ r)))) := by
  let d := neg_branch_zero_norm_data hη hr hc_mul hodd hasub hsum0 hbd hAct
  refine isCyclicCocycleParam_of_equiv (N₁ := 2 ^ 1) (N₂ := 2 ^ 1)
    (two_le_prime_pow Nat.prime_two hη) hAct
    (negBranchZeroNormEquiv hη hr hc_mul hodd hasub hsum0 hbd hAct) _ fun z₁ _ z₂ _ ↦ ?_
  have hev := cyclicCaseACohomEquiv_apply_intCast (p := 2) (k₁ := 1) (k₂ := 1) (m := r - 1)
    (n := r) Nat.prime_two (two_le_prime_pow Nat.prime_two hη) hAct
    d.1 d.2.1 d.2.2.1 d.2.2.2 hr (Nat.sub_le r 1) le_rfl 1 (by decide) (by omega) z₁ z₂
  have hγ_cast :
      (((2 : ℤ) ^ (r - 1) * (z₁ : ℤ) + (-(2 : ℤ) ^ (η - 1)) *
          ((2 : ℤ) ^ (r - r) * 1 * (z₂ : ℤ)) : ℤ) : ZMod (2 ^ r)) =
        ((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)) - ((2 ^ (η - 1) * z₂ : ℕ) : ZMod (2 ^ r)) := by
    rw [Nat.sub_self, pow_zero]; push_cast; ring
  have h𝔣_cast :
      (((2 : ℤ) ^ (r - r) * 1 * (z₂ : ℤ) : ℤ) : ZMod (2 ^ r)) = (z₂ : ZMod (2 ^ r)) := by simp
  simpa only [negBranchZeroNormEquiv, Nat.cast_ofNat, hγ_cast, h𝔣_cast, Int.cast_natCast] using hev

private lemma neg_one_prereqs {η r : ℕ} (hη : 1 ≤ η) :
    ((-(2 : ℤ) ^ (η - 1) : ℤ) : ZMod (2 ^ r)) * ((-1 : ZMod (2 ^ r)) - 1) =
        ((2 ^ η : ℕ) : ZMod (2 ^ r)) ∧
      (-1 : ZMod (2 ^ r)) - 1 = (2 : ZMod (2 ^ r)) ^ 1 * ((-1 : ℤ) : ZMod (2 ^ r)) ∧
      ∑ j ∈ Finset.range (2 ^ η), (-1 : ZMod (2 ^ r)) ^ j = 0 := by
  refine ⟨?_, by push_cast; ring, ?_⟩
  · push_cast
    calc (-((2 : ZMod (2 ^ r)) ^ (η - 1))) * (-1 - 1)
        = (2 : ZMod (2 ^ r)) ^ (η - 1) * 2 := by ring
      _ = (2 : ZMod (2 ^ r)) ^ η := by rw [← pow_succ, show (η - 1) + 1 = η by omega]
  · have hev_η : Even (2 ^ η) := even_two.pow_of_ne_zero (by omega)
    rw [sum_geom_neg_one_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd hev_η h]

/-- Additive isomorphism `ZMod 2 × ZMod 2 ≃+ CohomologyH2Socle hAct` for `H = ZMod (2 ^ η)`,
`I = ZMod (2 ^ r)` (`1 ≤ η`, `1 ≤ r`), and `a = -1`. -/
noncomputable def cohomologyH2TwoPowNegOneEquiv {η r : ℕ} (hη : 1 ≤ η) (hr : 1 ≤ r)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) (-1))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ZMod 2 × ZMod 2 ≃+ CohomologyH2Socle hAct :=
  let pr := neg_one_prereqs (r := r) hη
  negBranchZeroNormEquiv hη hr pr.1 (by decide) pr.2.1 pr.2.2 hbd hAct

/-- Representative parametrization and closed-form action/cocycle formulas for `a = -1` (`1 ≤ η`,
`1 ≤ r`). -/
theorem two_pow_neg_one_spec {η r : ℕ} (hη : 1 ≤ η) (hr : 1 ≤ r)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) (-1))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct 2 2
        (fun z₁ z₂ ↦
          (((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)) - ((2 ^ (η - 1) * z₂ : ℕ) : ZMod (2 ^ r)),
            (z₂ : ZMod (2 ^ r)))) ∧
      (∀ h y, bd h y = (-1 : ZMod (2 ^ r)) ^ h.toAdd.val * y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (2 ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          if Odd h.toAdd.val then 𝔣₀ * (l.toAdd.val : ZMod (2 ^ r)) else 0 := by
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  let pr := neg_one_prereqs (r := r) hη
  refine ⟨neg_branch_zero_norm_param hη hr pr.1 (by decide) pr.2.1 pr.2.2 hbd hAct,
    fun h y ↦ by rw [hbd, zmodMulActionBd_apply],
    fun 𝔣₀ h l ↦ ?_⟩
  · rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply,
      sum_geom_neg_one_eq_ite]
    rcases Nat.even_or_odd h.toAdd.val with he | ho
    · have hno : ¬ Odd h.toAdd.val := Nat.not_odd_iff_even.mpr he
      rw [ite_eq_left_iff.mpr fun h ↦ absurd he h, ite_eq_right_iff.mpr fun h ↦ absurd h hno]
      ring
    · have hne : ¬ Even h.toAdd.val := Nat.not_even_iff_odd.mpr ho
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd ho h]
      ring

end SharedTwoPowHelpers

/-! ### 2. Section 4.3: `p = 2`, `3 ≤ r ≤ η + 1` -/

section Section43

/-- Classification of admissible socle actions on `H = TrivialLeftBrace (ZMod (2 ^ η))` and
`I = ZMod (2 ^ r)` when `3 ≤ r ≤ η + 1`: there exists a unique `(sign, k)` with `k < 2 ^ (r - 2)`
such that `h ⬝ y = (±(1 + 4 * k)) ^ h * y`. -/
theorem exists_unique_action_two_pow_le_succ {η r : ℕ} (hr : 3 ≤ r) (hrη1 : r ≤ η + 1)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ∃! sk : Bool × ℕ, sk.2 < 2 ^ (r - 2) ∧
      bd = zmodMulActionBd (2 ^ η) (2 ^ r)
        (if sk.1 then ((1 + 4 * sk.2 : ℕ) : ZMod (2 ^ r))
          else -((1 + 4 * sk.2 : ℕ) : ZMod (2 ^ r))) := by
  have hη : 1 ≤ η := by omega
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  let a := (cyclicTrivialActionZModEquiv (2 ^ η) (2 ^ r)).symm ⟨bd, hAct⟩
  have hbd_a : bd = zmodMulActionBd (2 ^ η) (2 ^ r) a.1 :=
    (congrArg Subtype.val ((cyclicTrivialActionZModEquiv (2 ^ η) (2 ^ r)).apply_symm_apply
      ⟨bd, hAct⟩)).symm
  have hmin : min (r - 2) η = r - 2 := min_eq_left (by omega)
  obtain ⟨sgn, k, hk, ha_eq⟩ :=
    (pow_two_pow_eq_one_iff_gt_two_zmod (by omega) hη a.1).mp a.2
  have hk' : k < 2 ^ (r - 2) := by simpa [hmin] using hk
  have ha_eq' : a.1 = if sgn then ((1 + 4 * k : ℕ) : ZMod (2 ^ r))
      else -((1 + 4 * k : ℕ) : ZMod (2 ^ r)) := by
    simpa [hmin, show 2 ^ (r - (r - 2)) = 4 by rw [show r - (r - 2) = 2 by omega]; rfl] using ha_eq
  refine ⟨(sgn, k), ⟨hk', hbd_a.trans (by rw [ha_eq'])⟩, ?_⟩
  rintro ⟨sgn', k''⟩ ⟨hk'', hbd''⟩
  have heq := action_eval_at_one hd _ _ (hbd''.symm.trans (hbd_a.trans (by rw [ha_eq'])))
  have hinj := two_pow_signed_one_add_inj hr (e := 2) le_rfl (by omega) hk'' hk' heq
  exact Prod.ext hinj.1 hinj.2

/-- Section 4.3 Subcase 1 (`a = 1`, `3 ≤ r ≤ η + 1`): dichotomy between `r ≤ η` and `r = η + 1`. -/
theorem two_pow_le_succ_one_spec {η r : ℕ} (hr : 3 ≤ r) (hrη1 : r ≤ η + 1)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) 1)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    have hη : 1 ≤ η := by omega
    ((r ≤ η → IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct (2 ^ r) (2 ^ r)
        (fun z₁ z₂ ↦ ((z₁ : ZMod (2 ^ r)), (z₂ : ZMod (2 ^ r))))) ∧
      (r = η + 1 →
        IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct (2 ^ (r - 1)) (2 ^ (r - 1))
          (fun z₁ z₂ ↦ ((z₁ : ZMod (2 ^ r)), ((2 * z₂ : ℕ) : ZMod (2 ^ r)))))) ∧
      (∀ h y, bd h y = y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (2 ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          𝔣₀ * (h.toAdd.val : ZMod (2 ^ r)) * (l.toAdd.val : ZMod (2 ^ r)) := by
  have hη : 1 ≤ η := by omega
  rcases lt_or_ge η r with hlt | hge
  · have hreq : r = η + 1 := by omega
    have hspec := prime_pow_gt_zero_spec Nat.prime_two hη hlt hbd hAct
    refine ⟨⟨fun hle ↦ absurd hlt (not_lt.mpr hle), fun _ ↦ ?_⟩, hspec.2⟩
    simpa [show r - 1 = η by omega, show r - η = 1 by omega] using hspec.1
  · have hspec := prime_pow_le_zero_spec Nat.prime_two hη hge hbd hAct
    exact ⟨⟨fun _ ↦ hspec.1, fun hreq ↦ absurd hge (by omega)⟩, hspec.2⟩

private lemma le_pos_ne_zero_data {η r k u s : ℕ} (hr : 3 ≤ r) (hrη : r ≤ η)
    (hu : u < r - 2) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 4 * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    (0 : ℤ) • (cyclicTrivialEnd hAct - 1) = (2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r))) ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ r))) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (u + 2)))).range ∧
      (normEnd (cyclicTrivialEnd hAct) (2 ^ η) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - r))).range ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ r))) : ZMod (2 ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (r - u - 2)))).range := by
  have hη : 1 ≤ η := by omega
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  have hpz : ((2 ^ η : ℕ) : ZMod (2 ^ r)) = 0 := by
    rw [Nat.cast_pow]; exact zmod_prime_pow_eq_zero_of_le hrη
  have hasub : ((1 + 4 * k : ℕ) : ZMod (2 ^ r)) - 1 =
      (2 : ZMod (2 ^ r)) ^ (u + 2) * ((s : ℤ) : ZMod (2 ^ r)) := by
    rw [hk]; push_cast; rw [pow_add]; ring
  obtain ⟨hk₁, hrng⟩ := sub_one_ker_and_range_primePow Nat.prime_two hη (by omega)
    (int_not_dvd_natCast hs) hasub hbd hAct
  have hN : (normEnd (cyclicTrivialEnd hAct) (2 ^ η) : ZMod (2 ^ r) →+ _) =
      AddMonoidHom.mulLeft 0 := by
    rw [normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct]; congr 1
    have ha' : ((1 + 4 * k : ℕ) : ZMod (2 ^ r)) = 1 + 4 * (k : ZMod (2 ^ r)) := by push_cast; ring
    have hp0 : (2 : ZMod (2 ^ r)) ^ η = 0 := by
      simpa using zmod_prime_pow_eq_zero_of_le (p := 2) hrη
    simp_rw [ha']
    rw [sum_geom_one_add_four_mul_two (r := r) (η := η) (by omega) k, hp0]
  exact ⟨zsmul_sub_one_eq_nsmul_one_of_eq ha hbd hAct (by simp [hpz]),
    hk₁, hN ▸ ker_mulLeft_zero_eq_range_pow_zero 2 r,
    by simpa [show r - (r - (u + 2)) = r - (r - u - 2) by omega] using hrng⟩

/-- Additive isomorphism `ZMod (2 ^ (u + 2)) × ZMod (2 ^ (u + 2)) ≃+ CohomologyH2Socle hAct` when
`3 ≤ r ≤ η` and `a = 1 + 4 * k` (`k = 2 ^ u * s`, `u < r - 2`, `¬ 2 ∣ s`). -/
noncomputable def cohomologyH2TwoPowLePosNeZeroEquiv {η r k u s : ℕ} (hr : 3 ≤ r)
    (hrη : r ≤ η) (hu : u < r - 2) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 4 * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ZMod (2 ^ (u + 2)) × ZMod (2 ^ (u + 2)) ≃+ CohomologyH2Socle hAct :=
  let d := le_pos_ne_zero_data hr hrη hu hs hk hbd hAct
  cyclicCaseACohomEquiv (p := 2) (k₁ := u + 2) (k₂ := u + 2) (m := r - u - 2) (n := r)
    Nat.prime_two (two_le_prime_pow Nat.prime_two (by omega)) hAct
    d.1 d.2.1 d.2.2.1 d.2.2.2 (by omega) (by omega) le_rfl 1 (by decide) (by omega)

private lemma eq_succ_pos_ne_zero_data {η r k u s : ℕ} (hr : 3 ≤ r) (hreq : r = η + 1)
    (hu : u < r - 2) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 4 * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    let c : ℤ := (2 : ℤ) ^ (η - u - 2)
    c • (cyclicTrivialEnd hAct - 1) = (2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r))) ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ r))) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (u + 2)))).range ∧
      (normEnd (cyclicTrivialEnd hAct) (2 ^ η) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - η))).range ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ r))) : ZMod (2 ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (r - u - 2)))).range := by
  have hη : 1 ≤ η := by omega
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  have hasub : ((1 + 4 * k : ℕ) : ZMod (2 ^ r)) - 1 =
      (2 : ZMod (2 ^ r)) ^ (u + 2) * ((s : ℤ) : ZMod (2 ^ r)) := by
    rw [hk]; push_cast; rw [pow_add]; ring
  set c : ℤ := (2 : ℤ) ^ (η - u - 2)
  have hc : c • (cyclicTrivialEnd hAct - 1) =
      (2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r))) := by
    refine zsmul_sub_one_eq_nsmul_one_of_eq ha hbd hAct ?_
    rw [hasub]; dsimp only [c]
    set q : ℕ := s / 2
    have hs_odd : s = 2 * q + 1 := by dsimp only [q]; omega
    have hp0 : (2 : ZMod (2 ^ r)) ^ (η + 1) = 0 := zmod_prime_pow_eq_zero_of_le (by omega)
    rw [hs_odd]; push_cast
    have hmul : (2 : ZMod (2 ^ r)) ^ (η - u - 2) *
          ((2 : ZMod (2 ^ r)) ^ (u + 2) * (2 * (q : ZMod (2 ^ r)) + 1)) =
        (2 : ZMod (2 ^ r)) ^ η + (2 : ZMod (2 ^ r)) ^ (η + 1) * (q : ZMod (2 ^ r)) := by
      have h1 : (2 : ZMod (2 ^ r)) ^ (η - u - 2) * (2 : ZMod (2 ^ r)) ^ (u + 2) =
          (2 : ZMod (2 ^ r)) ^ η := by
        rw [← pow_add, show (η - u - 2) + (u + 2) = η by omega]
      have h2 : (2 : ZMod (2 ^ r)) ^ η * 2 = (2 : ZMod (2 ^ r)) ^ (η + 1) := by rw [pow_succ]
      linear_combination (2 * (q : ZMod (2 ^ r)) + 1) * h1 + (q : ZMod (2 ^ r)) * h2
    linear_combination hmul + (q : ZMod (2 ^ r)) * hp0
  obtain ⟨hk₁, hrng⟩ := sub_one_ker_and_range_primePow Nat.prime_two hη (by omega)
    (int_not_dvd_natCast hs) hasub hbd hAct
  have hk₂ : (normEnd (cyclicTrivialEnd hAct) (2 ^ η) : ZMod (2 ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - η))).range := by
    rw [normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct]
    have ha' : ((1 + 4 * k : ℕ) : ZMod (2 ^ r)) = 1 + 4 * (k : ZMod (2 ^ r)) := by push_cast; ring
    simp_rw [ha']
    rw [sum_geom_one_add_four_mul_two (r := r) (η := η) (by omega) k]
    exact ker_mulLeft_primePow (p := 2) (by omega)
  exact ⟨hc, hk₁, hk₂,
    by simpa [show r - (r - (u + 2)) = r - (r - u - 2) by omega] using hrng⟩

/-- Additive isomorphism `ZMod (2 ^ (u + 2)) × ZMod (2 ^ (u + 1)) ≃+ CohomologyH2Socle hAct` when
`3 ≤ r`, `r = η + 1`, and `a = 1 + 4 * k` (`k = 2 ^ u * s`, `u < r - 2`, `¬ 2 ∣ s`). -/
noncomputable def cohomologyH2TwoPowEqSuccPosNeZeroEquiv {η r k u s : ℕ} (hr : 3 ≤ r)
    (hreq : r = η + 1) (hu : u < r - 2) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 4 * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ZMod (2 ^ (u + 2)) × ZMod (2 ^ (u + 1)) ≃+ CohomologyH2Socle hAct :=
  let d := eq_succ_pos_ne_zero_data hr hreq hu hs hk hbd hAct
  cyclicCaseACohomEquiv (p := 2) (k₁ := u + 2) (k₂ := u + 1) (m := r - u - 2) (n := η)
    Nat.prime_two (two_le_prime_pow Nat.prime_two (by omega)) hAct
    d.1 d.2.1 d.2.2.1 d.2.2.2 (by omega) (by omega) (by omega) 1 (by decide) (by omega)

/-- Section 4.3 Subcase 3 (`a = 1 + 4 * k`, `k = 2 ^ u * s`, `u < r - 2`, `¬ 2 ∣ s`,
`3 ≤ r ≤ η + 1`): representative parametrization for `r ≤ η` and `r = η + 1`, plus closed-form
action and cocycle evaluations. -/
theorem two_pow_le_succ_pos_ne_zero_spec {η r k u s : ℕ} (hr : 3 ≤ r) (hrη1 : r ≤ η + 1)
    (hu : u < r - 2) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 4 * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    have hη : 1 ≤ η := by omega
    ((r ≤ η →
        IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct (2 ^ (u + 2)) (2 ^ (u + 2))
          (fun z₁ z₂ ↦
            (((2 ^ (r - u - 2) * z₁ : ℕ) : ZMod (2 ^ r)), (z₂ : ZMod (2 ^ r))))) ∧
      (r = η + 1 →
        IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct (2 ^ (u + 2)) (2 ^ (u + 1))
          (fun z₁ z₂ ↦
            (((2 ^ (r - u - 2) * z₁ + 2 ^ (η - u - 1) * z₂ : ℕ) : ZMod (2 ^ r)),
              ((2 * z₂ : ℕ) : ZMod (2 ^ r)))))) ∧
      (∀ h y, bd h y =
        (∑ i ∈ Finset.range (h.toAdd.val + 1),
          (h.toAdd.val.choose i : ZMod (2 ^ r)) * (4 : ZMod (2 ^ r)) ^ i *
            (k : ZMod (2 ^ r)) ^ i) * y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (2 ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          (∑ ℓ ∈ Finset.range h.toAdd.val,
            (h.toAdd.val.choose (ℓ + 1) : ZMod (2 ^ r)) *
              (4 : ZMod (2 ^ r)) ^ ℓ * (k : ZMod (2 ^ r)) ^ ℓ) *
            𝔣₀ * (l.toAdd.val : ZMod (2 ^ r)) := by
  have hη : 1 ≤ η := by omega
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  refine ⟨⟨fun hrη ↦ ?_, fun hreq ↦ ?_⟩, fun h y ↦ ?_, fun 𝔣₀ h l ↦ ?_⟩
  · let d := le_pos_ne_zero_data hr hrη hu hs hk hbd hAct
    refine isCyclicCocycleParam_of_equiv hd hAct
      (cohomologyH2TwoPowLePosNeZeroEquiv hr hrη hu hs hk hbd hAct) _ fun z₁ _ z₂ _ ↦ ?_
    have hev := cyclicCaseACohomEquiv_apply_intCast (p := 2) (k₁ := u + 2) (k₂ := u + 2)
      (m := r - u - 2) (n := r) Nat.prime_two (two_le_prime_pow Nat.prime_two hη) hAct
      d.1 d.2.1 d.2.2.1 d.2.2.2 (by omega) (by omega) le_rfl 1 (by decide) (by omega) z₁ z₂
    have hγ_cast :
        (((2 : ℤ) ^ (r - (u + 2)) * (z₁ : ℤ) + 0 * ((2 : ℤ) ^ (r - r) * 1 * (z₂ : ℤ)) : ℤ) :
            ZMod (2 ^ r)) = ((2 ^ (r - u - 2) * z₁ : ℕ) : ZMod (2 ^ r)) := by
      rw [show r - (u + 2) = r - u - 2 by omega]; push_cast; ring
    have h𝔣_cast : (((2 : ℤ) ^ (r - r) * 1 * (z₂ : ℤ) : ℤ) : ZMod (2 ^ r)) =
        (z₂ : ZMod (2 ^ r)) := by simp
    simpa only [cohomologyH2TwoPowLePosNeZeroEquiv, Nat.cast_ofNat, hγ_cast, h𝔣_cast,
      Int.cast_natCast] using hev
  · let d := eq_succ_pos_ne_zero_data hr hreq hu hs hk hbd hAct
    refine isCyclicCocycleParam_of_equiv hd hAct
      (cohomologyH2TwoPowEqSuccPosNeZeroEquiv hr hreq hu hs hk hbd hAct) _
        fun z₁ _ z₂ _ ↦ ?_
    have hev := cyclicCaseACohomEquiv_apply_intCast (p := 2) (k₁ := u + 2) (k₂ := u + 1)
      (m := r - u - 2) (n := η) Nat.prime_two (two_le_prime_pow Nat.prime_two hη) hAct
      d.1 d.2.1 d.2.2.1 d.2.2.2 (by omega) (by omega) (by omega) 1 (by decide) (by omega) z₁ z₂
    have hγ_cast :
        (((2 : ℤ) ^ (r - (u + 2)) * (z₁ : ℤ) + (2 : ℤ) ^ (η - u - 2) *
            ((2 : ℤ) ^ (r - η) * 1 * (z₂ : ℤ)) : ℤ) : ZMod (2 ^ r)) =
          ((2 ^ (r - u - 2) * z₁ + 2 ^ (η - u - 1) * z₂ : ℕ) : ZMod (2 ^ r)) := by
      rw [show r - (u + 2) = r - u - 2 by omega, show r - η = 1 by omega]
      push_cast
      have hmid : (2 : ZMod (2 ^ r)) ^ (η - u - 2) * (2 * (z₂ : ZMod (2 ^ r))) =
          (2 : ZMod (2 ^ r)) ^ (η - u - 1) * z₂ := by
        calc (2 : ZMod (2 ^ r)) ^ (η - u - 2) * (2 * (z₂ : ZMod (2 ^ r)))
            = ((2 : ZMod (2 ^ r)) ^ (η - u - 2) * 2) * z₂ := by ring
          _ = (2 : ZMod (2 ^ r)) ^ (η - u - 1) * z₂ := by
              rw [← pow_succ, show (η - u - 2) + 1 = η - u - 1 by omega]
      rw [hmid]
    have h𝔣_cast :
        (((2 : ℤ) ^ (r - η) * 1 * (z₂ : ℤ) : ℤ) : ZMod (2 ^ r)) =
          ((2 * z₂ : ℕ) : ZMod (2 ^ r)) := by
      rw [show r - η = 1 by omega]; push_cast; ring
    simpa only [cohomologyH2TwoPowEqSuccPosNeZeroEquiv, Nat.cast_ofNat, hγ_cast, h𝔣_cast,
      Int.cast_natCast] using hev
  · rw [hbd, zmodMulActionBd_apply]; congr 1
    rw [show ((1 + 4 * k : ℕ) : ZMod (2 ^ r)) = 1 + (4 : ZMod (2 ^ r)) * k by push_cast; rfl,
      one_add_pow_eq_sum_choose]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  · rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply]; congr 2
    rw [show ((1 + 4 * k : ℕ) : ZMod (2 ^ r)) = 1 + (4 : ZMod (2 ^ r)) * k by push_cast; rfl,
      sum_geom_one_add]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; ring

private lemma le_succ_neg_ne_zero_prereqs {η r k : ℕ} (hr : 3 ≤ r) (hrη1 : r ≤ η + 1) :
    ((-(2 : ℤ) ^ (η - 1) : ℤ) : ZMod (2 ^ r)) *
        ((-((1 + 4 * k : ℕ) : ZMod (2 ^ r))) - 1) = ((2 ^ η : ℕ) : ZMod (2 ^ r)) ∧
      ¬ (2 : ℤ) ∣ (-1 - 2 * (k : ℤ)) ∧
      (-((1 + 4 * k : ℕ) : ZMod (2 ^ r))) - 1 =
        (2 : ZMod (2 ^ r)) ^ 1 * ((-1 - 2 * (k : ℤ) : ℤ) : ZMod (2 ^ r)) ∧
      ∑ j ∈ Finset.range (2 ^ η), (-((1 + 4 * k : ℕ) : ZMod (2 ^ r))) ^ j = 0 := by
  refine ⟨?_, by rintro ⟨q, hq⟩; omega, by push_cast; ring, ?_⟩
  · have hp0 : (2 : ZMod (2 ^ r)) ^ (η + 1) = 0 := by
      simpa using zmod_prime_pow_eq_zero_of_le (p := 2) hrη1
    push_cast
    have hexp : (-((2 : ZMod (2 ^ r)) ^ (η - 1))) * (-(1 + 4 * (k : ZMod (2 ^ r))) - 1) =
        (2 : ZMod (2 ^ r)) ^ η + (2 : ZMod (2 ^ r)) ^ (η + 1) * (k : ZMod (2 ^ r)) := by
      conv_rhs => rw [show η = (η - 1) + 1 by omega, pow_succ, pow_succ]
      ring
    linear_combination hexp + (k : ZMod (2 ^ r)) * hp0
  · have ha' : (-((1 + 4 * k : ℕ) : ZMod (2 ^ r))) = -1 - 4 * (k : ZMod (2 ^ r)) := by
      push_cast; ring
    simp_rw [ha']
    exact sum_geom_neg_one_sub_four_mul_eq_zero (by omega) hrη1 k

/-- Additive isomorphism `ZMod 2 × ZMod 2 ≃+ CohomologyH2Socle hAct` when `3 ≤ r ≤ η + 1` and
`a = -1 - 4 * k`. -/
noncomputable def cohomologyH2TwoPowLeSuccNegNeZeroEquiv {η r k : ℕ} (hr : 3 ≤ r)
    (hrη1 : r ≤ η + 1)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) (-((1 + 4 * k : ℕ) : ZMod (2 ^ r))))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ZMod 2 × ZMod 2 ≃+ CohomologyH2Socle hAct :=
  let pr := le_succ_neg_ne_zero_prereqs (k := k) hr hrη1
  negBranchZeroNormEquiv (by omega) (by omega) pr.1 pr.2.1 pr.2.2.1 pr.2.2.2 hbd hAct

/-- Section 4.3 Subcase 4 (`a = -1 - 4 * k`, `3 ≤ r ≤ η + 1`): representative parametrization and
closed-form action and `altBinomSum` cocycle evaluations. -/
theorem two_pow_le_succ_neg_ne_zero_spec {η r k : ℕ} (hr : 3 ≤ r) (hrη1 : r ≤ η + 1)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) (-((1 + 4 * k : ℕ) : ZMod (2 ^ r))))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    have hη : 1 ≤ η := by omega
    IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct 2 2
        (fun z₁ z₂ ↦
          (((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)) - ((2 ^ (η - 1) * z₂ : ℕ) : ZMod (2 ^ r)),
            (z₂ : ZMod (2 ^ r)))) ∧
      (∀ h y, bd h y =
        (-1 : ZMod (2 ^ r)) ^ h.toAdd.val *
          (∑ i ∈ Finset.range (h.toAdd.val + 1),
            (h.toAdd.val.choose i : ZMod (2 ^ r)) * (4 : ZMod (2 ^ r)) ^ i *
              (k : ZMod (2 ^ r)) ^ i) * y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (2 ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          (∑ ℓ ∈ Finset.range h.toAdd.val,
            (altBinomSum h.toAdd.val ℓ : ZMod (2 ^ r)) * (4 : ZMod (2 ^ r)) ^ ℓ *
              (k : ZMod (2 ^ r)) ^ ℓ) * 𝔣₀ * (l.toAdd.val : ZMod (2 ^ r)) := by
  have hη : 1 ≤ η := by omega
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  let pr := le_succ_neg_ne_zero_prereqs (k := k) hr hrη1
  refine ⟨neg_branch_zero_norm_param hη (by omega) pr.1 pr.2.1 pr.2.2.1 pr.2.2.2 hbd hAct,
    fun h y ↦ ?_, fun 𝔣₀ h l ↦ ?_⟩
  · rw [hbd, zmodMulActionBd_apply]; congr 1
    have hneg : (-((1 + 4 * k : ℕ) : ZMod (2 ^ r))) ^ h.toAdd.val =
        (-1 : ZMod (2 ^ r)) ^ h.toAdd.val * (1 + (4 : ZMod (2 ^ r)) * k) ^ h.toAdd.val := by
      rw [← mul_pow]; congr 1; push_cast; ring
    rw [hneg, one_add_pow_eq_sum_choose]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  · rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply]; congr 2
    have ha' : (-((1 + 4 * k : ℕ) : ZMod (2 ^ r))) = -1 - (4 : ZMod (2 ^ r)) * k := by
      push_cast; ring
    simp_rw [ha']
    rw [sum_geom_neg_one_sub]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; ring

/-- Complete Section 4.3 classification of socle actions and `H²` cocycle representatives when
`3 ≤ r ≤ η + 1`. -/
theorem two_pow_extensions_le_succ {η r : ℕ} (hr : 3 ≤ r) (hrη1 : r ≤ η + 1)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    have hη : 1 ≤ η := by omega
    ∃! sk : Bool × ℕ, sk.2 < 2 ^ (r - 2) ∧
      bd = zmodMulActionBd (2 ^ η) (2 ^ r)
        (if sk.1 then ((1 + 4 * sk.2 : ℕ) : ZMod (2 ^ r))
          else -((1 + 4 * sk.2 : ℕ) : ZMod (2 ^ r))) ∧
      ((sk = (true, 0) →
          (r ≤ η → IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct (2 ^ r) (2 ^ r)
              (fun z₁ z₂ ↦ ((z₁ : ZMod (2 ^ r)), (z₂ : ZMod (2 ^ r))))) ∧
          (r = η + 1 →
            IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct
              (2 ^ (r - 1)) (2 ^ (r - 1))
              (fun z₁ z₂ ↦ ((z₁ : ZMod (2 ^ r)), ((2 * z₂ : ℕ) : ZMod (2 ^ r)))))) ∧
        (sk = (false, 0) →
          IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct 2 2
            (fun z₁ z₂ ↦
              (((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)) -
                ((2 ^ (η - 1) * z₂ : ℕ) : ZMod (2 ^ r)), (z₂ : ZMod (2 ^ r))))) ∧
        (sk.1 = true → sk.2 ≠ 0 → ∃! us : ℕ × ℕ, us.1 < r - 2 ∧ ¬ 2 ∣ us.2 ∧
          sk.2 = 2 ^ us.1 * us.2 ∧
          (r ≤ η →
            IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct
              (2 ^ (us.1 + 2)) (2 ^ (us.1 + 2))
              (fun z₁ z₂ ↦
                (((2 ^ (r - us.1 - 2) * z₁ : ℕ) : ZMod (2 ^ r)), (z₂ : ZMod (2 ^ r))))) ∧
          (r = η + 1 →
            IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct
              (2 ^ (us.1 + 2)) (2 ^ (us.1 + 1))
              (fun z₁ z₂ ↦
                (((2 ^ (r - us.1 - 2) * z₁ + 2 ^ (η - us.1 - 1) * z₂ : ℕ) : ZMod (2 ^ r)),
                  ((2 * z₂ : ℕ) : ZMod (2 ^ r)))))) ∧
        (sk.1 = false → sk.2 ≠ 0 →
          IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct 2 2
            (fun z₁ z₂ ↦
              (((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)) -
                ((2 ^ (η - 1) * z₂ : ℕ) : ZMod (2 ^ r)), (z₂ : ZMod (2 ^ r)))))) := by
  have hη : 1 ≤ η := by omega
  obtain ⟨sk, ⟨hsk, hbd⟩, huniq⟩ := exists_unique_action_two_pow_le_succ hr hrη1 hAct
  refine ⟨sk, ⟨hsk, hbd, ?_, ?_, ?_, ?_⟩, fun sk' ⟨hsk', hbd', _⟩ ↦ huniq sk' ⟨hsk', hbd'⟩⟩
  · rintro rfl
    exact (two_pow_le_succ_one_spec hr hrη1 (by simpa using hbd) hAct).1
  · rintro rfl
    exact (two_pow_neg_one_spec hη (by omega) (by simpa using hbd) hAct).1
  · intro hsgn hk0
    obtain ⟨us, ⟨hu, hs, hkeq⟩, hus_uniq⟩ :=
      exists_unique_prime_pow_mul_not_dvd Nat.prime_two hk0 hsk
    have hbd' : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 4 * sk.2 : ℕ) : ZMod (2 ^ r)) := by
      simpa [hsgn] using hbd
    refine ⟨us, ⟨hu, hs, hkeq,
        (two_pow_le_succ_pos_ne_zero_spec hr hrη1 hu hs hkeq hbd' hAct).1⟩,
      fun us' ⟨hu', hs', hkeq', _⟩ ↦ hus_uniq us' ⟨hu', hs', hkeq'⟩⟩
  · intro hsgn _
    have hbd' : bd = zmodMulActionBd (2 ^ η) (2 ^ r)
        (-((1 + 4 * sk.2 : ℕ) : ZMod (2 ^ r))) := by simpa [hsgn] using hbd
    exact (two_pow_le_succ_neg_ne_zero_spec hr hrη1 hbd' hAct).1

end Section43

/-! ### 3. Section 4.4: `p = 2`, `1 ≤ η`, `η + 1 < r` -/

section Section44

/-- Classification of admissible socle actions on `H = TrivialLeftBrace (ZMod (2 ^ η))` and
`I = ZMod (2 ^ r)` when `1 ≤ η` and `η + 1 < r`: there exists a unique `(sign, k)` with
`k < 2 ^ η` such that `h ⬝ y = (±(1 + 2 ^ (r - η) * k)) ^ h * y`. -/
theorem exists_unique_action_two_pow_gt_succ {η r : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ∃! sk : Bool × ℕ, sk.2 < 2 ^ η ∧
      bd = zmodMulActionBd (2 ^ η) (2 ^ r)
        (if sk.1 then ((1 + 2 ^ (r - η) * sk.2 : ℕ) : ZMod (2 ^ r))
          else -((1 + 2 ^ (r - η) * sk.2 : ℕ) : ZMod (2 ^ r))) := by
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  let a := (cyclicTrivialActionZModEquiv (2 ^ η) (2 ^ r)).symm ⟨bd, hAct⟩
  have hbd_a : bd = zmodMulActionBd (2 ^ η) (2 ^ r) a.1 :=
    (congrArg Subtype.val ((cyclicTrivialActionZModEquiv (2 ^ η) (2 ^ r)).apply_symm_apply
      ⟨bd, hAct⟩)).symm
  have hmin : min (r - 2) η = η := min_eq_right (by omega)
  obtain ⟨sgn, k, hk, ha_eq⟩ :=
    (pow_two_pow_eq_one_iff_gt_two_zmod (by omega) hη a.1).mp a.2
  have hk' : k < 2 ^ η := by simpa [hmin] using hk
  have ha_eq' : a.1 = if sgn then ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))
      else -((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)) := by simpa [hmin] using ha_eq
  refine ⟨(sgn, k), ⟨hk', hbd_a.trans (by rw [ha_eq'])⟩, ?_⟩
  rintro ⟨sgn', k''⟩ ⟨hk'', hbd''⟩
  have heq := action_eval_at_one hd _ _ (hbd''.symm.trans (hbd_a.trans (by rw [ha_eq'])))
  have hinj := two_pow_signed_one_add_inj (r := r) (e := r - η) (by omega) (by omega)
    (Nat.sub_le r η) (by simpa [show r - (r - η) = η by omega] using hk'')
    (by simpa [show r - (r - η) = η by omega] using hk') heq
  exact Prod.ext hinj.1 hinj.2

private lemma sum_geom_two_pow_pos_gt {η r k u s : ℕ} (hη : 1 ≤ η) (hηr : η < r)
    (hk : k = 2 ^ u * s) :
    ∑ j ∈ Finset.range (2 ^ η), ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)) ^ j =
      (2 : ZMod (2 ^ r)) ^ η * ((1 - (2 : ℤ) ^ (r + u - η - 1) * s : ℤ) : ZMod (2 ^ r)) := by
  have ha' : ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)) =
      (1 + (2 ^ (r - η + u) * s : ℕ) : ZMod (2 ^ r)) := by
    rw [hk]; push_cast; rw [pow_add]; ring
  simp_rw [ha']
  rw [sum_geom_one_add_two_pow_gt hη hηr]; push_cast; rfl

private lemma gt_succ_pos_lt_data {η r k u s : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r)
    (hu : u < η) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s) (hlt : r + u < 2 * η)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    let s' : ℤ := Classical.choose (exists_inv_zmod_prime_pow (r := r) Nat.prime_two hs)
    let c : ℤ := (2 : ℤ) ^ (2 * η - r - u) * s'
    c • (cyclicTrivialEnd hAct - 1) = (2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r))) ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ r))) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (r + u - η)))).range ∧
      (normEnd (cyclicTrivialEnd hAct) (2 ^ η) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - η))).range ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ r))) : ZMod (2 ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (η - u)))).range := by
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  set a : ZMod (2 ^ r) := ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  let s' : ℤ := Classical.choose (exists_inv_zmod_prime_pow (r := r) Nat.prime_two hs)
  have hs' : (s' : ZMod (2 ^ r)) * (s : ZMod (2 ^ r)) = 1 :=
    Classical.choose_spec (exists_inv_zmod_prime_pow (r := r) Nat.prime_two hs)
  let c : ℤ := (2 : ℤ) ^ (2 * η - r - u) * s'
  have hasub : a - 1 = (2 : ZMod (2 ^ r)) ^ (r + u - η) * ((s : ℤ) : ZMod (2 ^ r)) := by
    dsimp only [a]; rw [hk, show r + u - η = (r - η) + u by omega]; push_cast; rw [pow_add]; ring
  have hc : c • (cyclicTrivialEnd hAct - 1) =
      (2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r))) := by
    refine zsmul_sub_one_eq_nsmul_one_of_eq ha hbd hAct ?_
    rw [hasub]; dsimp only [c]; push_cast
    calc (2 : ZMod (2 ^ r)) ^ (2 * η - r - u) * s' *
          ((2 : ZMod (2 ^ r)) ^ (r + u - η) * s)
        = (2 : ZMod (2 ^ r)) ^ ((2 * η - r - u) + (r + u - η)) *
            ((s' : ZMod (2 ^ r)) * s) := by rw [pow_add]; ring
      _ = (2 : ZMod (2 ^ r)) ^ η := by
          rw [show (2 * η - r - u) + (r + u - η) = η by omega, hs', mul_one]
  obtain ⟨hk₁, hrng⟩ := sub_one_ker_and_range_primePow Nat.prime_two hη (by omega)
    (int_not_dvd_natCast hs) hasub hbd hAct
  have hk₂ : (normEnd (cyclicTrivialEnd hAct) (2 ^ η) : ZMod (2 ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - η))).range := by
    rw [normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct,
      sum_geom_two_pow_pos_gt hη (by omega) hk]
    exact ker_mulLeft_primePow_mul Nat.prime_two (by omega)
      (int_two_not_dvd_one_sub_two_pow_mul (by omega) s)
  exact ⟨hc, hk₁, hk₂,
    by simpa [show r - (r - (r + u - η)) = r - (η - u) by omega] using hrng⟩

/-- Additive isomorphism `ZMod (2 ^ (r + u - η)) × ZMod (2 ^ u) ≃+ CohomologyH2Socle hAct` when
`1 ≤ η`, `η + 1 < r`, `a = 1 + 2 ^ (r - η) * k` (`k = 2 ^ u * s`, `u < η`, `¬ 2 ∣ s`), and
`r + u < 2 * η`. -/
noncomputable def cohomologyH2TwoPowGtSuccPosLtEquiv {η r k u s : ℕ} (hη : 1 ≤ η)
    (hηr : η + 1 < r) (hu : u < η) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s) (hlt : r + u < 2 * η)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ZMod (2 ^ (r + u - η)) × ZMod (2 ^ u) ≃+ CohomologyH2Socle hAct :=
  let d := gt_succ_pos_lt_data hη hηr hu hs hk hlt hbd hAct
  cyclicCaseACohomEquiv (p := 2) (k₁ := r + u - η) (k₂ := u) (m := η - u) (n := η)
    Nat.prime_two (two_le_prime_pow Nat.prime_two hη) hAct d.1 d.2.1 d.2.2.1 d.2.2.2
    (by omega) (Nat.sub_le η u) (by omega) s (int_not_dvd_natCast hs) (by omega)

/-- Section 4.4 Subcase 3 (`a = 1 + 2 ^ (r - η) * k`, `k = 2 ^ u * s`, `r + u < 2 * η`):
representative parametrization and closed-form action and cocycle evaluations. -/
theorem two_pow_gt_succ_pos_lt_spec {η r k u s : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r)
    (hu : u < η) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s) (hlt : r + u < 2 * η)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct (2 ^ (r + u - η)) (2 ^ u)
        (fun z₁ z₂ ↦
          (((2 ^ (η - u) * (z₁ + z₂) : ℕ) : ZMod (2 ^ r)),
            ((2 ^ (r - η) * s * z₂ : ℕ) : ZMod (2 ^ r)))) ∧
      (∀ h y, bd h y =
        (∑ i ∈ Finset.range (h.toAdd.val + 1),
          (h.toAdd.val.choose i : ZMod (2 ^ r)) *
            (2 : ZMod (2 ^ r)) ^ ((r - η) * i) * (k : ZMod (2 ^ r)) ^ i) * y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (2 ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          (∑ ℓ ∈ Finset.range h.toAdd.val,
            (h.toAdd.val.choose (ℓ + 1) : ZMod (2 ^ r)) *
              (2 : ZMod (2 ^ r)) ^ ((r - η) * ℓ) * (k : ZMod (2 ^ r)) ^ ℓ) *
            𝔣₀ * (l.toAdd.val : ZMod (2 ^ r)) := by
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  let s' : ℤ := Classical.choose (exists_inv_zmod_prime_pow (r := r) Nat.prime_two hs)
  have hs' : (s' : ZMod (2 ^ r)) * (s : ZMod (2 ^ r)) = 1 :=
    Classical.choose_spec (exists_inv_zmod_prime_pow (r := r) Nat.prime_two hs)
  let d := gt_succ_pos_lt_data hη hηr hu hs hk hlt hbd hAct
  refine ⟨isCyclicCocycleParam_of_equiv hd hAct
      (cohomologyH2TwoPowGtSuccPosLtEquiv hη hηr hu hs hk hlt hbd hAct) _
        fun z₁ _ z₂ _ ↦ ?_,
    fun h y ↦ ?_, fun 𝔣₀ h l ↦ ?_⟩
  · have hev := cyclicCaseACohomEquiv_apply_intCast (p := 2) (k₁ := r + u - η) (k₂ := u)
      (m := η - u) (n := η) Nat.prime_two (two_le_prime_pow Nat.prime_two hη) hAct
      d.1 d.2.1 d.2.2.1 d.2.2.2 (by omega) (Nat.sub_le η u) (by omega) s
      (int_not_dvd_natCast hs) (by omega) z₁ z₂
    have hγ_cast :
        (((2 : ℤ) ^ (r - (r + u - η)) * (z₁ : ℤ) + ((2 : ℤ) ^ (2 * η - r - u) * s') *
            ((2 : ℤ) ^ (r - η) * s * (z₂ : ℤ)) : ℤ) : ZMod (2 ^ r)) =
          ((2 ^ (η - u) * (z₁ + z₂) : ℕ) : ZMod (2 ^ r)) := by
      rw [show r - (r + u - η) = η - u by omega]; push_cast
      have hmid : (2 : ZMod (2 ^ r)) ^ (2 * η - r - u) * s' *
          ((2 : ZMod (2 ^ r)) ^ (r - η) * s * z₂) =
          (2 : ZMod (2 ^ r)) ^ (η - u) * ((s' : ZMod (2 ^ r)) * s) * z₂ := by
        rw [show η - u = (2 * η - r - u) + (r - η) by omega, pow_add]; ring
      rw [hmid, hs', mul_one]; ring
    have h𝔣_cast :
        (((2 : ℤ) ^ (r - η) * s * (z₂ : ℤ) : ℤ) : ZMod (2 ^ r)) =
          ((2 ^ (r - η) * s * z₂ : ℕ) : ZMod (2 ^ r)) := by push_cast; ring
    dsimp only [s'] at hγ_cast
    simpa only [cohomologyH2TwoPowGtSuccPosLtEquiv, Nat.cast_ofNat, hγ_cast, h𝔣_cast,
      Int.cast_natCast] using hev
  · rw [hbd, zmodMulActionBd_apply]; congr 1
    rw [show ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)) =
        1 + (2 : ZMod (2 ^ r)) ^ (r - η) * k by push_cast; rfl,
      one_add_pow_eq_sum_choose]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← pow_mul]; ring
  · rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply]; congr 2
    rw [show ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)) =
        1 + (2 : ZMod (2 ^ r)) ^ (r - η) * k by push_cast; rfl,
      sum_geom_one_add]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [mul_pow, ← pow_mul]; ring

private lemma gt_succ_pos_ge_data {η r k u s : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r)
    (hu : u < η) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s) (hge : 2 * η ≤ r + u)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    let c : ℤ := (2 : ℤ) ^ (r + u - 2 * η) * s
    cyclicTrivialEnd hAct - 1 = c • ((2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r)))) ∧
      ((c • normEnd (cyclicTrivialEnd hAct) (2 ^ η) : AddMonoid.End (ZMod (2 ^ r))) :
          ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (r - η + u)))).range ∧
      (((2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r)))) : ZMod (2 ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (r - η)))).range ∧
      (((2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r)))) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - η))).range := by
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  set a : ZMod (2 ^ r) := ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  set c : ℤ := (2 : ℤ) ^ (r + u - 2 * η) * s
  have hc : cyclicTrivialEnd hAct - 1 =
      c • ((2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r)))) := by
    refine sub_one_eq_zsmul_nsmul_one_of_eq ha hbd hAct ?_
    dsimp only [a, c]; rw [hk]; push_cast
    rw [show (2 : ZMod (2 ^ r)) ^ (r + u - 2 * η) * s * (2 : ZMod (2 ^ r)) ^ η =
        (2 : ZMod (2 ^ r)) ^ ((r + u - 2 * η) + η) * s by rw [pow_add]; ring,
      show (r + u - 2 * η) + η = (r - η) + u by omega, pow_add]; ring
  have hcN : ((c • normEnd (cyclicTrivialEnd hAct) (2 ^ η) : AddMonoid.End (ZMod (2 ^ r))) :
      ZMod (2 ^ r) →+ _) =
      AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - η + u) *
        (((s : ℤ) * (1 - (2 : ℤ) ^ (r + u - η - 1) * s) : ℤ) : ZMod (2 ^ r))) := by
    rw [zsmul_normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct c,
      sum_geom_two_pow_pos_gt hη (by omega) hk]
    congr 1; dsimp only [c]; push_cast
    rw [show (2 : ZMod (2 ^ r)) ^ (r + u - 2 * η) * s *
          ((2 : ZMod (2 ^ r)) ^ η * (1 - (2 : ZMod (2 ^ r)) ^ (r + u - η - 1) * s)) =
        (2 : ZMod (2 ^ r)) ^ ((r + u - 2 * η) + η) *
          (s * (1 - (2 : ZMod (2 ^ r)) ^ (r + u - η - 1) * s)) by rw [pow_add]; ring,
      show (r + u - 2 * η) + η = r - η + u by omega]
  obtain ⟨hrng, hk₂⟩ := nsmul_primePow_range_and_ker (p := 2) (η := η) (r := r) (by omega)
  exact ⟨hc, by
      rw [hcN]
      exact ker_mulLeft_primePow_mul Nat.prime_two (by omega)
        (int_two_not_dvd_mul_one_sub_two_pow (by omega) hs),
    hrng, hk₂⟩

/-- Additive isomorphism `ZMod (2 ^ u) × ZMod (2 ^ η) ≃+ CohomologyH2Socle hAct` when `1 ≤ η`,
`η + 1 < r`, `a = 1 + 2 ^ (r - η) * k` (`k = 2 ^ u * s`, `u < η`, `¬ 2 ∣ s`), and
`2 * η ≤ r + u`. -/
noncomputable def cohomologyH2TwoPowGtSuccPosGeEquiv {η r k u s : ℕ} (hη : 1 ≤ η)
    (hηr : η + 1 < r) (hu : u < η) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s) (hge : 2 * η ≤ r + u)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ZMod (2 ^ u) × ZMod (2 ^ η) ≃+ CohomologyH2Socle hAct :=
  let d := gt_succ_pos_ge_data hη hηr hu hs hk hge hbd hAct
  cyclicCaseBCohomEquiv (p := 2) (k₁ := u) (k₂ := η) (m := r - η) (n := r - η + u)
    Nat.prime_two (two_le_prime_pow Nat.prime_two hη) hAct d.1 d.2.1 d.2.2.1 d.2.2.2
    (by omega) (by omega) 1 (by decide) (by omega) (by omega)

/-- Section 4.4 Subcase 4 (`a = 1 + 2 ^ (r - η) * k`, `k = 2 ^ u * s`, `2 * η ≤ r + u`):
representative parametrization and simplified linear action and cocycle evaluations. -/
theorem two_pow_gt_succ_pos_ge_spec {η r k u s : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r)
    (hu : u < η) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s) (hge : 2 * η ≤ r + u)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct (2 ^ u) (2 ^ η)
        (fun z₁ z₂ ↦
          (((2 ^ (η - u) * z₁ : ℕ) : ZMod (2 ^ r)),
            ((2 ^ (r - η) * (s * z₁ + z₂) : ℕ) : ZMod (2 ^ r)))) ∧
      (∀ h y, bd h y =
        (1 + (2 : ZMod (2 ^ r)) ^ (r - η) * (k : ZMod (2 ^ r)) *
          (h.toAdd.val : ZMod (2 ^ r))) * y) ∧
      ∀ γ 𝔣₀,
        ((cyclicStdSymmCocycle (two_le_prime_pow Nat.prime_two hη) γ).1,
          -cyclicTrivialF (2 ^ η) (cyclicTrivialEnd hAct) 𝔣₀) ∈ twoCocycles hAct →
        ∀ h l, (cyclicTrivialF (2 ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          𝔣₀ * (h.toAdd.val : ZMod (2 ^ r)) * (l.toAdd.val : ZMod (2 ^ r)) := by
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  set a : ZMod (2 ^ r) := ((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  let d := gt_succ_pos_ge_data hη hηr hu hs hk hge hbd hAct
  refine ⟨isCyclicCocycleParam_of_equiv hd hAct
      (cohomologyH2TwoPowGtSuccPosGeEquiv hη hηr hu hs hk hge hbd hAct) _
        fun z₁ _ z₂ _ ↦ ?_,
    fun h y ↦ ?_, fun γ 𝔣₀ hcoc h l ↦ ?_⟩
  · have hev := cyclicCaseBCohomEquiv_apply_intCast (p := 2) (k₁ := u) (k₂ := η) (m := r - η)
      (n := r - η + u) Nat.prime_two (two_le_prime_pow Nat.prime_two hη) hAct
      d.1 d.2.1 d.2.2.1 d.2.2.2 (by omega) (by omega) 1 (by decide) (by omega) (by omega) z₁ z₂
    have hγ_cast :
        (((2 : ℤ) ^ (r - (r - η + u)) * 1 * (z₁ : ℤ) : ℤ) : ZMod (2 ^ r)) =
          ((2 ^ (η - u) * z₁ : ℕ) : ZMod (2 ^ r)) := by
      rw [show r - (r - η + u) = η - u by omega]; push_cast; ring
    have h𝔣_cast :
        (((2 : ℤ) ^ (r - η) * (z₂ : ℤ) + ((2 : ℤ) ^ (r + u - 2 * η) * s) *
            ((2 : ℤ) ^ (r - (r - η + u)) * 1 * (z₁ : ℤ)) : ℤ) : ZMod (2 ^ r)) =
          ((2 ^ (r - η) * (s * z₁ + z₂) : ℕ) : ZMod (2 ^ r)) := by
      rw [show r - (r - η + u) = η - u by omega]; push_cast
      rw [show (2 : ZMod (2 ^ r)) ^ (r + u - 2 * η) * s *
            ((2 : ZMod (2 ^ r)) ^ (η - u) * 1 * z₁) =
          (2 : ZMod (2 ^ r)) ^ ((r + u - 2 * η) + (η - u)) * s * z₁ by rw [pow_add]; ring,
        show (r + u - 2 * η) + (η - u) = r - η by omega]; ring
    simpa only [cohomologyH2TwoPowGtSuccPosGeEquiv, Nat.cast_ofNat, hγ_cast, h𝔣_cast,
      Int.cast_natCast] using hev
  · rw [hbd, zmodMulActionBd_apply]; congr 1
    have ha_eq : a = 1 + ((2 ^ (r - η + u) * s : ℕ) : ZMod (2 ^ r)) := by
      dsimp only [a]; rw [hk]; push_cast; rw [pow_add]; ring
    have hpow := one_add_pow_mul_eq_of_le (p := 2) (r := r) (e := r - η + u) (by omega) s
      h.toAdd.val
    rw [ha_eq]; push_cast at hpow ⊢; rw [hpow, hk]; push_cast; rw [pow_add]; ring
  · have hT2 : normEnd (cyclicTrivialEnd hAct) (2 ^ η) 𝔣₀ = 0 :=
      ((cyclicStdSymmCocycle_pair_neg_mem_twoCocycles_iff hd hAct γ 𝔣₀).mp hcoc).2
    have hker : 𝔣₀ ∈ (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - η))).range := by
      have hN := congrArg (fun f : ZMod (2 ^ r) →+ ZMod (2 ^ r) ↦ f 𝔣₀)
        (normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct)
      change normEnd (cyclicTrivialEnd hAct) (2 ^ η) 𝔣₀ = _ at hN
      rw [sum_geom_two_pow_pos_gt hη (by omega) hk, hT2] at hN
      have hm : 𝔣₀ ∈ (AddMonoidHom.mulLeft (((2 : ℕ) : ZMod (2 ^ r)) ^ η *
          ((1 - (2 : ℤ) ^ (r + u - η - 1) * s : ℤ) : ZMod (2 ^ r)))).ker := by
        simpa using hN.symm
      simpa using (ker_mulLeft_primePow_mul (p := 2) Nat.prime_two (by omega)
        (int_two_not_dvd_one_sub_two_pow_mul (by omega) s)).le hm
    obtain ⟨w, hw⟩ := hker
    have ha_mul : ∀ j : ℕ, a ^ j * 𝔣₀ = 𝔣₀ := fun j ↦ by
      have ha1 : a * 𝔣₀ = 𝔣₀ := by
        have hp0 := zmod_prime_pow_eq_zero_of_le (p := 2) (r := r) (η := 2 * r - 2 * η + u)
          (by omega)
        have hw' : (2 : ZMod (2 ^ r)) ^ (r - η) * w = 𝔣₀ := hw
        rw [← hw']; dsimp only [a]; rw [hk]; push_cast
        have hexp : (2 : ZMod (2 ^ r)) ^ (r - η) * ((2 : ZMod (2 ^ r)) ^ u * s) *
            ((2 : ZMod (2 ^ r)) ^ (r - η) * w) =
            (2 : ZMod (2 ^ r)) ^ (2 * r - 2 * η + u) * (s * w) := by
          rw [show 2 * r - 2 * η + u = (r - η) + u + (r - η) by omega, pow_add, pow_add]; ring
        linear_combination hexp + (s * w) * hp0
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, ih, ha1]
    rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply, Finset.sum_mul]
    simp_rw [ha_mul]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma gt_succ_neg_even_prereqs {η r k u s : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r)
    (heven : Even k) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s) :
    ((-(2 : ℤ) ^ (η - 1) : ℤ) : ZMod (2 ^ r)) *
        ((-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) - 1) = ((2 ^ η : ℕ) : ZMod (2 ^ r)) ∧
      ¬ (2 : ℤ) ∣ (-1 - (2 : ℤ) ^ (r - η - 1) * (k : ℤ)) ∧
      (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) - 1 =
        (2 : ZMod (2 ^ r)) ^ 1 * ((-1 - (2 : ℤ) ^ (r - η - 1) * k : ℤ) : ZMod (2 ^ r)) ∧
      ∑ j ∈ Finset.range (2 ^ η), (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) ^ j = 0 := by
  obtain ⟨q, hq⟩ := heven
  have hu1 : 1 ≤ u := by
    by_contra hu0
    have hu0' : u = 0 := by omega
    rw [hu0', pow_zero, one_mul] at hk
    exact hs ⟨q, by omega⟩
  refine ⟨?_, int_two_not_dvd_neg_one_sub_two_pow_mul (by omega) k, ?_, ?_⟩
  · have hp0 : (2 : ZMod (2 ^ r)) ^ r = 0 := by
      simpa using zmod_prime_pow_eq_zero_of_le (p := 2) le_rfl
    rw [hq, ← two_mul]; push_cast
    have hexp : (-((2 : ZMod (2 ^ r)) ^ (η - 1))) *
          (-(1 + (2 : ZMod (2 ^ r)) ^ (r - η) * (2 * q)) - 1) =
        (2 : ZMod (2 ^ r)) ^ η + (2 : ZMod (2 ^ r)) ^ r * (q : ZMod (2 ^ r)) := by
      have h1 : (2 : ZMod (2 ^ r)) ^ (η - 1) * 2 = (2 : ZMod (2 ^ r)) ^ η := by
        rw [← pow_succ, show (η - 1) + 1 = η by omega]
      have h2 : (2 : ZMod (2 ^ r)) ^ (η - 1) * ((2 : ZMod (2 ^ r)) ^ (r - η) * 2) =
          (2 : ZMod (2 ^ r)) ^ r := by
        calc (2 : ZMod (2 ^ r)) ^ (η - 1) * ((2 : ZMod (2 ^ r)) ^ (r - η) * 2)
            = ((2 : ZMod (2 ^ r)) ^ (η - 1) * 2) * (2 : ZMod (2 ^ r)) ^ (r - η) := by ring
          _ = (2 : ZMod (2 ^ r)) ^ r := by rw [h1, ← pow_add, show η + (r - η) = r by omega]
      linear_combination (1 : ZMod (2 ^ r)) * h1 + (q : ZMod (2 ^ r)) * h2
    linear_combination hexp + (q : ZMod (2 ^ r)) * hp0
  · push_cast
    rw [show (2 : ZMod (2 ^ r)) ^ (r - η) = 2 * (2 : ZMod (2 ^ r)) ^ (r - η - 1) by
      conv_lhs => rw [show r - η = (r - η - 1) + 1 by omega, pow_succ']]
    ring
  · have ha' : (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) =
        -1 - ((2 ^ (r - η + u) * s : ℕ) : ZMod (2 ^ r)) := by
      rw [hk]; push_cast; rw [pow_add]; ring
    simp_rw [ha']
    rw [sum_geom_neg_one_sub_two_pow_gt hη hηr]; push_cast
    have hp0 : (2 : ZMod (2 ^ r)) ^ (r + u - 1) = 0 := by
      simpa using zmod_prime_pow_eq_zero_of_le (p := 2) (r := r) (η := r + u - 1) (by omega)
    rw [hp0, zero_mul, neg_zero]

/-- Additive isomorphism `ZMod 2 × ZMod 2 ≃+ CohomologyH2Socle hAct` when `1 ≤ η`, `η + 1 < r`,
`a = -1 - 2 ^ (r - η) * k` (`k = 2 ^ u * s`, `¬ 2 ∣ s`), and `Even k`. -/
noncomputable def cohomologyH2TwoPowGtSuccNegEvenEquiv {η r k u s : ℕ} (hη : 1 ≤ η)
    (hηr : η + 1 < r) (heven : Even k) (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ZMod 2 × ZMod 2 ≃+ CohomologyH2Socle hAct :=
  let pr := gt_succ_neg_even_prereqs hη hηr heven hs hk
  negBranchZeroNormEquiv hη (by omega) pr.1 pr.2.1 pr.2.2.1 pr.2.2.2 hbd hAct

private lemma gt_succ_neg_odd_data {η r k : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r) (hodd : Odd k)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    let c : ℤ := -(2 : ℤ) ^ (η - 1) * (1 + (2 : ℤ) ^ (r - η - 1) * k)
    c • (cyclicTrivialEnd hAct - 1) = (2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r))) ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ r))) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - 1))).range ∧
      (normEnd (cyclicTrivialEnd hAct) (2 ^ η) : ZMod (2 ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (r - 1)))).range ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (2 ^ r))) : ZMod (2 ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (r - 1)))).range := by
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  set c : ℤ := -(2 : ℤ) ^ (η - 1) * (1 + (2 : ℤ) ^ (r - η - 1) * k)
  have hc : c • (cyclicTrivialEnd hAct - 1) =
      (2 ^ η) • (1 : AddMonoid.End (ZMod (2 ^ r))) := by
    refine zsmul_sub_one_eq_nsmul_one_of_eq ha hbd hAct ?_
    have hp1 : (2 : ZMod (2 ^ r)) ^ r = 0 := zmod_prime_pow_eq_zero_of_le (p := 2) le_rfl
    have hp2 : (2 : ZMod (2 ^ r)) ^ (2 * r - η - 2) = 0 :=
      zmod_prime_pow_eq_zero_of_le (p := 2) (by omega)
    have hsplit : (2 : ZMod (2 ^ r)) ^ (r - η) = 2 * (2 : ZMod (2 ^ r)) ^ (r - η - 1) := by
      conv_lhs => rw [show r - η = (r - η - 1) + 1 by omega, pow_succ']
    have h1 : (2 : ZMod (2 ^ r)) ^ (η - 1) * 2 = (2 : ZMod (2 ^ r)) ^ η := by
      rw [← pow_succ, show (η - 1) + 1 = η by omega]
    set x : ZMod (2 ^ r) := (2 : ZMod (2 ^ r)) ^ (r - η - 1) * k
    have hx1 : (2 : ZMod (2 ^ r)) ^ η * (2 * x) = 0 := by
      dsimp only [x]
      calc (2 : ZMod (2 ^ r)) ^ η * (2 * ((2 : ZMod (2 ^ r)) ^ (r - η - 1) * k))
          = ((2 : ZMod (2 ^ r)) ^ (η + (r - η - 1) + 1)) * k := by rw [pow_succ, pow_add]; ring
        _ = (2 : ZMod (2 ^ r)) ^ r * k := by rw [show η + (r - η - 1) + 1 = r by omega]
        _ = 0 := by rw [hp1, zero_mul]
    have hx2 : (2 : ZMod (2 ^ r)) ^ η * x ^ 2 = 0 := by
      dsimp only [x]
      calc (2 : ZMod (2 ^ r)) ^ η * ((2 : ZMod (2 ^ r)) ^ (r - η - 1) * k) ^ 2
          = (2 : ZMod (2 ^ r)) ^ (η + (r - η - 1) + (r - η - 1)) * (k : ZMod (2 ^ r)) ^ 2 := by
              rw [pow_add, pow_add]; ring
        _ = (2 : ZMod (2 ^ r)) ^ (2 * r - η - 2) * (k : ZMod (2 ^ r)) ^ 2 := by
              rw [show η + (r - η - 1) + (r - η - 1) = 2 * r - η - 2 by omega]
        _ = 0 := by rw [hp2, zero_mul]
    dsimp only [c]; push_cast; rw [hsplit]
    calc (-((2 : ZMod (2 ^ r)) ^ (η - 1)) * (1 + x)) *
          (-(1 + 2 * (2 : ZMod (2 ^ r)) ^ (r - η - 1) * k) - 1)
        = (-((2 : ZMod (2 ^ r)) ^ (η - 1)) * (1 + x)) * (-2 * (1 + x)) := by
            dsimp only [x]; ring
      _ = ((2 : ZMod (2 ^ r)) ^ (η - 1) * 2) * (1 + 2 * x + x ^ 2) := by ring
      _ = (2 : ZMod (2 ^ r)) ^ η + (2 : ZMod (2 ^ r)) ^ η * (2 * x) +
            (2 : ZMod (2 ^ r)) ^ η * x ^ 2 := by rw [h1]; ring
      _ = (2 : ZMod (2 ^ r)) ^ η := by rw [hx1, hx2, add_zero, add_zero]
  have hasub : (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) - 1 =
      (2 : ZMod (2 ^ r)) ^ 1 * ((-1 - (2 : ℤ) ^ (r - η - 1) * k : ℤ) : ZMod (2 ^ r)) := by
    push_cast
    rw [show (2 : ZMod (2 ^ r)) ^ (r - η) = 2 * (2 : ZMod (2 ^ r)) ^ (r - η - 1) by
      conv_lhs => rw [show r - η = (r - η - 1) + 1 by omega, pow_succ']]
    ring
  obtain ⟨hk₁, hrng⟩ := sub_one_ker_and_range_primePow Nat.prime_two hη (by omega)
    (int_two_not_dvd_neg_one_sub_two_pow_mul (by omega) k) hasub hbd hAct
  have hk₂ : (normEnd (cyclicTrivialEnd hAct) (2 ^ η) : ZMod (2 ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ r)) ^ (r - (r - 1)))).range := by
    rw [normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct]
    have ha' : (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) =
        -1 - ((2 ^ (r - η + 0) * k : ℕ) : ZMod (2 ^ r)) := by push_cast; ring
    simp_rw [ha']
    rw [sum_geom_neg_one_sub_two_pow_gt hη hηr]
    have hcast : ((-((2 : ℤ) ^ (r + 0 - 1) * k) : ℤ) : ZMod (2 ^ r)) =
        (((2 : ℕ) : ZMod (2 ^ r)) ^ (r - 1)) * ((-(k : ℤ) : ℤ) : ZMod (2 ^ r)) := by
      rw [show r + 0 - 1 = r - 1 by omega]; push_cast; ring
    rw [hcast]
    have hndvd : ¬ (2 : ℤ) ∣ -(k : ℤ) := by
      obtain ⟨q, rfl⟩ := hodd; rintro ⟨m, hm⟩; omega
    exact ker_mulLeft_primePow_mul (p := 2) Nat.prime_two (by omega) hndvd
  exact ⟨hc, hk₁, hk₂, hrng⟩

/-- Additive isomorphism `ZMod 2 × ZMod 1 ≃+ CohomologyH2Socle hAct` when `1 ≤ η`, `η + 1 < r`,
`a = -1 - 2 ^ (r - η) * k`, and `Odd k`. -/
noncomputable def cohomologyH2TwoPowGtSuccNegOddEquiv {η r k : ℕ} (hη : 1 ≤ η)
    (hηr : η + 1 < r) (hodd : Odd k)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ZMod 2 × ZMod 1 ≃+ CohomologyH2Socle hAct :=
  let d := gt_succ_neg_odd_data hη hηr hodd hbd hAct
  cyclicCaseACohomEquiv (p := 2) (k₁ := 1) (k₂ := 0) (m := r - 1) (n := r - 1)
    Nat.prime_two (two_le_prime_pow Nat.prime_two hη) hAct d.1 d.2.1 d.2.2.1 d.2.2.2
    (by omega) le_rfl (Nat.sub_le r 1) 1 (by decide) (Nat.sub_self _).symm

/-- Section 4.4 Subcase 5 (`a = -1 - 2 ^ (r - η) * k`, `k = 2 ^ u * s`, `¬ 2 ∣ s`):
parity dichotomy (`Even k` vs `Odd k`) and closed-form action and `altBinomSum` cocycle formulas. -/
theorem two_pow_gt_succ_neg_ne_zero_spec {η r k u s : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r)
    (hs : ¬ 2 ∣ s) (hk : k = 2 ^ u * s)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ((Even k →
        IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct 2 2
          (fun z₁ z₂ ↦
            (((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)) -
              ((2 ^ (η - 1) * z₂ : ℕ) : ZMod (2 ^ r)), (z₂ : ZMod (2 ^ r))))) ∧
      (Odd k →
        IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct 2 1
          (fun z₁ _ ↦ (((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)), 0)))) ∧
      (∀ h y, bd h y =
        (-1 : ZMod (2 ^ r)) ^ h.toAdd.val *
          (∑ i ∈ Finset.range (h.toAdd.val + 1),
            (h.toAdd.val.choose i : ZMod (2 ^ r)) *
              (2 : ZMod (2 ^ r)) ^ ((r - η) * i) * (k : ZMod (2 ^ r)) ^ i) * y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (2 ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          (∑ ℓ ∈ Finset.range h.toAdd.val,
            (altBinomSum h.toAdd.val ℓ : ZMod (2 ^ r)) *
              (2 : ZMod (2 ^ r)) ^ ((r - η) * ℓ) * (k : ZMod (2 ^ r)) ^ ℓ) *
            𝔣₀ * (l.toAdd.val : ZMod (2 ^ r)) := by
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  refine ⟨⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩, fun h y ↦ ?_, fun 𝔣₀ h l ↦ ?_⟩
  · let pr := gt_succ_neg_even_prereqs hη hηr heven hs hk
    exact neg_branch_zero_norm_param hη (by omega) pr.1 pr.2.1 pr.2.2.1 pr.2.2.2 hbd hAct
  · let d := gt_succ_neg_odd_data hη hηr hodd hbd hAct
    refine isCyclicCocycleParam_of_equiv (N₁ := 2 ^ 1) (N₂ := 2 ^ 0)
      (two_le_prime_pow Nat.prime_two hη) hAct
      (cohomologyH2TwoPowGtSuccNegOddEquiv hη hηr hodd hbd hAct) _
        fun z₁ _ z₂ hz₂ ↦ ?_
    have hz₂0 : z₂ = 0 := by omega
    have hev := cyclicCaseACohomEquiv_apply_intCast (p := 2) (k₁ := 1) (k₂ := 0) (m := r - 1)
      (n := r - 1) Nat.prime_two (two_le_prime_pow Nat.prime_two hη) hAct
      d.1 d.2.1 d.2.2.1 d.2.2.2 (by omega) le_rfl (Nat.sub_le r 1) 1 (by decide)
      (Nat.sub_self _).symm z₁ z₂
    have hγ_cast :
        (((2 : ℤ) ^ (r - 1) * (z₁ : ℤ) + (-(2 : ℤ) ^ (η - 1) * (1 + (2 : ℤ) ^ (r - η - 1) * k)) *
            ((2 : ℤ) ^ (r - (r - 1)) * 1 * (z₂ : ℤ)) : ℤ) : ZMod (2 ^ r)) =
          ((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)) := by rw [hz₂0]; push_cast; ring
    have h𝔣_cast :
        (((2 : ℤ) ^ (r - (r - 1)) * 1 * (z₂ : ℤ) : ℤ) : ZMod (2 ^ r)) = 0 := by rw [hz₂0]; simp
    simpa only [cohomologyH2TwoPowGtSuccNegOddEquiv, Nat.cast_ofNat, hγ_cast, h𝔣_cast,
      Int.cast_natCast] using hev
  · rw [hbd, zmodMulActionBd_apply]; congr 1
    have hneg : (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) ^ h.toAdd.val =
        (-1 : ZMod (2 ^ r)) ^ h.toAdd.val *
          (1 + (2 : ZMod (2 ^ r)) ^ (r - η) * k) ^ h.toAdd.val := by
      rw [← mul_pow]; congr 1; push_cast; ring
    rw [hneg, one_add_pow_eq_sum_choose]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← pow_mul]; ring
  · rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply]; congr 2
    have ha' : (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) =
        -1 - (2 : ZMod (2 ^ r)) ^ (r - η) * k := by push_cast; ring
    simp_rw [ha']
    rw [sum_geom_neg_one_sub]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [mul_pow, ← pow_mul]; ring

/-- Complete Section 4.4 classification of socle actions and `H²` cocycle representatives when
`1 ≤ η` and `η + 1 < r`. -/
theorem two_pow_extensions_gt_succ {η r : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    ∃! sk : Bool × ℕ, sk.2 < 2 ^ η ∧
      bd = zmodMulActionBd (2 ^ η) (2 ^ r)
        (if sk.1 then ((1 + 2 ^ (r - η) * sk.2 : ℕ) : ZMod (2 ^ r))
          else -((1 + 2 ^ (r - η) * sk.2 : ℕ) : ZMod (2 ^ r))) ∧
      ((sk = (true, 0) →
          IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct (2 ^ η) (2 ^ η)
            (fun z₁ z₂ ↦ ((z₁ : ZMod (2 ^ r)), ((2 ^ (r - η) * z₂ : ℕ) : ZMod (2 ^ r))))) ∧
        (sk = (false, 0) →
          IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct 2 2
            (fun z₁ z₂ ↦
              (((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)) -
                ((2 ^ (η - 1) * z₂ : ℕ) : ZMod (2 ^ r)), (z₂ : ZMod (2 ^ r))))) ∧
        (sk.1 = true → sk.2 ≠ 0 → ∃! us : ℕ × ℕ, us.1 < η ∧ ¬ 2 ∣ us.2 ∧
          sk.2 = 2 ^ us.1 * us.2 ∧
          (r + us.1 < 2 * η →
            IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct
              (2 ^ (r + us.1 - η)) (2 ^ us.1)
              (fun z₁ z₂ ↦
                (((2 ^ (η - us.1) * (z₁ + z₂) : ℕ) : ZMod (2 ^ r)),
                  ((2 ^ (r - η) * us.2 * z₂ : ℕ) : ZMod (2 ^ r))))) ∧
          (2 * η ≤ r + us.1 →
            IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct (2 ^ us.1) (2 ^ η)
              (fun z₁ z₂ ↦
                (((2 ^ (η - us.1) * z₁ : ℕ) : ZMod (2 ^ r)),
                  ((2 ^ (r - η) * (us.2 * z₁ + z₂) : ℕ) : ZMod (2 ^ r)))))) ∧
        (sk.1 = false → sk.2 ≠ 0 → ∃! us : ℕ × ℕ, us.1 < η ∧ ¬ 2 ∣ us.2 ∧
          sk.2 = 2 ^ us.1 * us.2 ∧
          (Even sk.2 →
            IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct 2 2
              (fun z₁ z₂ ↦
                (((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)) -
                  ((2 ^ (η - 1) * z₂ : ℕ) : ZMod (2 ^ r)), (z₂ : ZMod (2 ^ r))))) ∧
          (Odd sk.2 →
            IsCyclicCocycleParam (two_le_prime_pow Nat.prime_two hη) hAct 2 1
              (fun z₁ _ ↦ (((2 ^ (r - 1) * z₁ : ℕ) : ZMod (2 ^ r)), 0))))) := by
  obtain ⟨sk, ⟨hsk, hbd⟩, huniq⟩ := exists_unique_action_two_pow_gt_succ hη hηr hAct
  refine ⟨sk, ⟨hsk, hbd, ?_, ?_, ?_, ?_⟩, fun sk' ⟨hsk', hbd', _⟩ ↦ huniq sk' ⟨hsk', hbd'⟩⟩
  · rintro rfl
    exact (prime_pow_gt_zero_spec Nat.prime_two hη (by omega) (by simpa using hbd) hAct).1
  · rintro rfl
    exact (two_pow_neg_one_spec hη (by omega) (by simpa using hbd) hAct).1
  · intro hsgn hk0
    obtain ⟨us, ⟨hu, hs, hkeq⟩, hus_uniq⟩ :=
      exists_unique_prime_pow_mul_not_dvd Nat.prime_two hk0 hsk
    have hbd' : bd = zmodMulActionBd (2 ^ η) (2 ^ r)
        ((1 + 2 ^ (r - η) * sk.2 : ℕ) : ZMod (2 ^ r)) := by simpa [hsgn] using hbd
    refine ⟨us, ⟨hu, hs, hkeq,
        fun hlt ↦ (two_pow_gt_succ_pos_lt_spec hη hηr hu hs hkeq hlt hbd' hAct).1,
        fun hge ↦ (two_pow_gt_succ_pos_ge_spec hη hηr hu hs hkeq hge hbd' hAct).1⟩,
      fun us' ⟨hu', hs', hkeq', _⟩ ↦ hus_uniq us' ⟨hu', hs', hkeq'⟩⟩
  · intro hsgn hk0
    obtain ⟨us, ⟨hu, hs, hkeq⟩, hus_uniq⟩ :=
      exists_unique_prime_pow_mul_not_dvd Nat.prime_two hk0 hsk
    have hbd' : bd = zmodMulActionBd (2 ^ η) (2 ^ r)
        (-((1 + 2 ^ (r - η) * sk.2 : ℕ) : ZMod (2 ^ r))) := by simpa [hsgn] using hbd
    refine ⟨us, ⟨hu, hs, hkeq,
        (two_pow_gt_succ_neg_ne_zero_spec hη hηr hs hkeq hbd' hAct).1⟩,
      fun us' ⟨hu', hs', hkeq', _⟩ ↦ hus_uniq us' ⟨hu', hs', hkeq'⟩⟩

/-! ### 4. Final remark simplification and counterexample to unamended action print -/

private lemma sum_neg_one_pow_mul_nat_even (q : ℕ) :
    ∑ j ∈ Finset.range (2 * q), (-1 : ℤ) ^ j * (j : ℤ) = -(q : ℤ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, pow_succ, pow_mul, neg_one_sq, one_pow]; push_cast; ring

private lemma sum_neg_one_pow_mul_nat_odd (q : ℕ) :
    ∑ j ∈ Finset.range (2 * q + 1), (-1 : ℤ) ^ j * (j : ℤ) = (q : ℤ) := by
  rw [Finset.sum_range_succ, sum_neg_one_pow_mul_nat_even, pow_mul, neg_one_sq, one_pow]
  push_cast; ring

/-- Repaired simplified action and cocycle formulas when `1 ≤ η`, `η + 1 < r`,
`a = -1 - 2 ^ (r - η) * k`, `k = 2 ^ u * s`, and `2 * η ≤ r + u`. -/
theorem two_pow_gt_succ_neg_ge_simplified {η r k u s : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r)
    (hk : k = 2 ^ u * s) (hge : 2 * η ≤ r + u)
    {bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r)}
    (hbd : bd = zmodMulActionBd (2 ^ η) (2 ^ r) (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0) :
    (∀ h y, bd h y =
      (-1 : ZMod (2 ^ r)) ^ h.toAdd.val *
        (1 + (2 : ZMod (2 ^ r)) ^ (r - η) * (k : ZMod (2 ^ r)) *
          (h.toAdd.val : ZMod (2 ^ r))) * y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (2 ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          if Even h.toAdd.val then
            -(2 : ZMod (2 ^ r)) ^ (r - η - 1) * (k : ZMod (2 ^ r)) * 𝔣₀ *
              (h.toAdd.val : ZMod (2 ^ r)) * (l.toAdd.val : ZMod (2 ^ r))
          else
            𝔣₀ * (l.toAdd.val : ZMod (2 ^ r)) +
              (2 : ZMod (2 ^ r)) ^ (r - η - 1) * (k : ZMod (2 ^ r)) * 𝔣₀ *
                ((h.toAdd.val - 1 : ℕ) : ZMod (2 ^ r)) * (l.toAdd.val : ZMod (2 ^ r)) := by
  have hd : 2 ≤ 2 ^ η := two_le_prime_pow Nat.prime_two hη
  have : NeZero (2 ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd Nat.prime_two hη hbd hAct
  have ha_eq : (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) =
      -1 - ((2 ^ (r - η + u) * s : ℕ) : ZMod (2 ^ r)) := by
    rw [hk]; push_cast; rw [pow_add]; ring
  have h2pow : (2 : ZMod (2 ^ r)) ^ (r - η) = 2 * (2 : ZMod (2 ^ r)) ^ (r - η - 1) := by
    conv_lhs => rw [show r - η = (r - η - 1) + 1 by omega, pow_succ']
  refine ⟨fun h y ↦ ?_, fun 𝔣₀ h l ↦ ?_⟩
  · rw [hbd, zmodMulActionBd_apply, ha_eq]
    have hpow := neg_one_sub_pow_mul_eq_of_le (r := r) (e := r - η + u) (by omega) s
      h.toAdd.val
    push_cast at hpow ⊢; rw [hpow, hk]; push_cast; rw [pow_add]; ring
  · rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply, ha_eq]
    have hsum := sum_geom_neg_one_sub_mul_eq_of_le (r := r) (e := r - η + u) (by omega) s
      h.toAdd.val
    push_cast at hsum ⊢
    have hk_pow : (2 : ZMod (2 ^ r)) ^ (r - η + u) * (s : ZMod (2 ^ r)) =
        (2 : ZMod (2 ^ r)) ^ (r - η) * (k : ZMod (2 ^ r)) := by
      rw [hk]; push_cast; rw [pow_add]; ring
    rw [hsum, hk_pow, sum_geom_neg_one_eq_ite]
    rcases Nat.even_or_odd h.toAdd.val with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hev : Even h.toAdd.val := ⟨q, hq⟩
      have hlin : ∑ j ∈ Finset.range h.toAdd.val, (-1 : ZMod (2 ^ r)) ^ j * (j : ZMod (2 ^ r)) =
          -(q : ZMod (2 ^ r)) := by
        have hz := congrArg (fun z : ℤ ↦ (z : ZMod (2 ^ r))) (sum_neg_one_pow_mul_nat_even q)
        rw [hq, ← two_mul]; simpa using hz
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd hev hne,
        ite_eq_left_iff.mpr fun hne ↦ absurd hev hne, hlin, hq, h2pow]
      push_cast; ring
    · have hnot_even : ¬ Even h.toAdd.val := Nat.not_even_iff_odd.mpr ⟨q, hq⟩
      have hlin : ∑ j ∈ Finset.range h.toAdd.val, (-1 : ZMod (2 ^ r)) ^ j * (j : ZMod (2 ^ r)) =
          (q : ZMod (2 ^ r)) := by
        have hz := congrArg (fun z : ℤ ↦ (z : ZMod (2 ^ r))) (sum_neg_one_pow_mul_nat_odd q)
        rw [hq]; simpa using hz
      rw [ite_eq_right_iff.mpr fun hev ↦ absurd hev hnot_even,
        ite_eq_right_iff.mpr fun hev ↦ absurd hev hnot_even, hlin,
        show h.toAdd.val - 1 = 2 * q by omega, h2pow]
      push_cast; ring

/-- Literal printed action formula `(-1) ^ h * (1 + 2 ^ (r - η) * k) * y` from the final remark of
Section 4.4 (omitting the factor `h` multiplying `2 ^ (r - η) * k`). -/
@[expose] def remark44ActionPaperRaw (η r k : ℕ) (h : TrivialLeftBrace (ZMod (2 ^ η)))
    (y : ZMod (2 ^ r)) : ZMod (2 ^ r) :=
  (-1 : ZMod (2 ^ r)) ^ h.toAdd.val *
    (1 + (2 : ZMod (2 ^ r)) ^ (r - η) * (k : ZMod (2 ^ r))) * y

/-- Unfolding equation for `remark44ActionPaperRaw`. -/
theorem remark44ActionPaperRaw_def (η r k : ℕ) :
    remark44ActionPaperRaw η r k = fun h y ↦
      (-1 : ZMod (2 ^ r)) ^ h.toAdd.val *
        (1 + (2 : ZMod (2 ^ r)) ^ (r - η) * (k : ZMod (2 ^ r))) * y := rfl

@[simp, grind =]
theorem remark44ActionPaperRaw_apply (η r k : ℕ) (h : TrivialLeftBrace (ZMod (2 ^ η)))
    (y : ZMod (2 ^ r)) :
    remark44ActionPaperRaw η r k h y =
      (-1 : ZMod (2 ^ r)) ^ h.toAdd.val *
        (1 + (2 : ZMod (2 ^ r)) ^ (r - η) * (k : ZMod (2 ^ r))) * y := rfl

/-- Counterexample to the literal action formula `remark44ActionPaperRaw` under all hypotheses of
Section 4.4 and the final remark (`η = 2`, `r = 4`, `k = 2`, `u = 1`, `s = 1`, `r + u = 5 ≥ 2 * η`)
on the nonzero element `h = ofAdd 2` and `y = 1` (`bd h y = 1` whereas
`remark44ActionPaperRaw` evaluates to `9` in `ZMod 16`). -/
theorem exists_counterexample_remark44ActionPaperRaw :
    ∃ (η r k u s : ℕ)
      (bd : TrivialLeftBrace (ZMod (2 ^ η)) → ZMod (2 ^ r) → ZMod (2 ^ r))
      (h : TrivialLeftBrace (ZMod (2 ^ η))) (y : ZMod (2 ^ r)),
      1 ≤ η ∧ η + 1 < r ∧ k ≠ 0 ∧ k < 2 ^ η ∧ u < η ∧ ¬ 2 ∣ s ∧ k = 2 ^ u * s ∧
        2 * η ≤ r + u ∧
        bd = zmodMulActionBd (2 ^ η) (2 ^ r)
          (-((1 + 2 ^ (r - η) * k : ℕ) : ZMod (2 ^ r))) ∧
        LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (2 ^ η))) (ZMod (2 ^ r)) bd 0 ∧
        h ≠ 0 ∧ bd h y = 1 ∧ remark44ActionPaperRaw η r k h y = 9 ∧
        bd h y ≠ remark44ActionPaperRaw η r k h y := by
  have ha : (-((1 + 2 ^ (4 - 2) * 2 : ℕ) : ZMod (2 ^ 4))) ^ (2 ^ 2) = 1 := by decide
  refine ⟨2, 4, 2, 1, 1,
    zmodMulActionBd (2 ^ 2) (2 ^ 4) (-((1 + 2 ^ (4 - 2) * 2 : ℕ) : ZMod (2 ^ 4))),
    TrivialLeftBrace.ofAdd 2, 1,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    rfl, isExtensionAction_zmodMulActionBd (d := 2 ^ 2) (m := 2 ^ 4) ha, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hv : (2 : ZMod 4) = 0 := congrArg TrivialLeftBrace.toAdd h0
    revert hv; decide
  · rw [zmodMulActionBd_apply]; decide
  · rw [remark44ActionPaperRaw_apply]; decide
  · rw [zmodMulActionBd_apply, remark44ActionPaperRaw_apply]; decide

end Section44

end Papers.arxiv_2506_12341
