module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglai Wang, Bryn Davies, Marc
   Martí-Sabaté, "Edge modes in modulated metamaterials based on the three-gap theorem",
   arXiv:2501.05402 (v1), https://arxiv.org/abs/2501.05402. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05402.ThreeGapGeometry

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relation to SSH and SSH-3 Models

Formalization of the SSH-$n$ model definition for unit-interval partitions and the exact
characterizations showing that three-gap point sets $\{x_i\}_{i=0}^{N-1}$ coincide with SSH-2 or
SSH-3 models only for $N = 2$ ($\theta \neq 1/2$) and $N = 3$ ($\theta \neq 1/3, 2/3$),
respectively (`arXiv:2501.05402v1`, Appendix A).

## Main declarations

- `unitIntervalGaps`: nearest-neighbour gap lengths $d_i = y_{i+1} - y_i$ on $[0, 1)$ with
  $y_m = 1$, together with `unitIntervalGaps_def`, `unitIntervalGaps_of_lt`,
  `unitIntervalGaps_last`, `unitIntervalGaps_pos`, `sum_unitIntervalGaps`, and
  `unitIntervalGaps_threeGapUnitSorted`.
- `IsSSHModel`: periodic unit-interval partition predicate (`isSSHModel_iff`), together with
  non-vacuity witnesses `isSSHModel_two_one_third`, `isSSHModel_three_one_fourth`, and negative
  witness `not_isSSHModel_three_one_third`.
- `prop_ssh2_iff`: `IsSSHModel 2 (threeGapUnitSorted θ hN hinj) ↔ N = 2 ∧ θ ≠ 1 / 2`.
- `prop_ssh3_iff`: `IsSSHModel 3 (threeGapUnitSorted θ hN hinj) ↔ N = 3 ∧ θ ≠ 1 / 3 ∧ θ ≠ 2 / 3`.

## Source correspondence

- `main.tex`, Appendix A (`\label{app:SSH}`, `arXiv:2501.05402v1`):
  - Definition A.1 (`main.tex:676–682`): `unitIntervalGaps`, `IsSSHModel`.
  - Proposition A.1 (`main.tex:686–704`): `prop_ssh2_iff`.
  - Proposition A.2 (`main.tex:706–745`): `prop_ssh3_iff`.
-/

public section

namespace Papers.arxiv_2501_05402

open scoped BigOperators

section SSHDefinitions

/-- Nearest-neighbour gap lengths `d_i = y_{i+1} - y_i` on `[0, 1)` for `y : Fin m → ℝ`,
with wrap-around endpoint `y_m = 1` giving `1 - y_{m-1}` at `i = m - 1`. -/
def unitIntervalGaps {m : ℕ} (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  if h : i.1 + 1 < m then y ⟨i.1 + 1, h⟩ - y i else 1 - y i

/-- Definitional equation for `unitIntervalGaps`. -/
theorem unitIntervalGaps_def {m : ℕ} (y : Fin m → ℝ) (i : Fin m) :
    unitIntervalGaps y i =
      if h : i.1 + 1 < m then y ⟨i.1 + 1, h⟩ - y i else 1 - y i := by
  rw [unitIntervalGaps]

/-- Characterization of interior gaps `unitIntervalGaps` for `i.1 + 1 < m`. -/
theorem unitIntervalGaps_of_lt {m : ℕ} (y : Fin m → ℝ) {i : Fin m} (hi : i.1 + 1 < m) :
    unitIntervalGaps y i = y ⟨i.1 + 1, hi⟩ - y i := by
  rw [unitIntervalGaps_def, dite_eq_left hi]

/-- Characterization of the final gap `unitIntervalGaps` at `⟨m - 1, _⟩` when `0 < m`. -/
theorem unitIntervalGaps_last {m : ℕ} (y : Fin m → ℝ) (hm : 0 < m) :
    unitIntervalGaps y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ =
      1 - y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  rw [unitIntervalGaps_def, dite_eq_right (by dsimp; omega)]

/-- Strict positivity of `unitIntervalGaps y i` when `y` is strictly increasing in `(-∞, 1)`. -/
theorem unitIntervalGaps_pos {m : ℕ} {y : Fin m → ℝ} (hy : StrictMono y)
    (hy1 : ∀ i : Fin m, y i < 1) (i : Fin m) :
    0 < unitIntervalGaps y i := by
  rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp i.isLt) with hi | hi
  · rw [unitIntervalGaps_of_lt y hi]
    exact sub_pos.mpr (hy (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
  · have hil : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hil, unitIntervalGaps_last y (by omega)]
    exact sub_pos.mpr (hy1 _)

/-- Sum of `unitIntervalGaps y` equals `1` whenever `0 < m` and `y 0 = 0`. -/
theorem sum_unitIntervalGaps {m : ℕ} {y : Fin m → ℝ} (hm : 0 < m) (hy0 : y ⟨0, hm⟩ = 0) :
    ∑ i : Fin m, unitIntervalGaps y i = 1 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have htel : ∀ k (f : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      simp_rw [show ∀ i : Fin k, i.castSucc.succ = i.succ.castSucc from fun _ ↦ Fin.ext rfl]
      rw [ih (fun i ↦ f i.castSucc),
        show (Fin.last k).succ = Fin.last (k + 1) from Fin.ext rfl, Fin.castSucc_zero]
      ring
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin m', unitIntervalGaps y i.castSucc = y i.succ - y i.castSucc := fun i ↦ by
    rw [unitIntervalGaps_of_lt y (by simp [Fin.val_castSucc])]; rfl
  simp_rw [hcast]
  have hlast : unitIntervalGaps y (Fin.last m') = 1 - y (Fin.last m') := by
    rw [show (Fin.last m' : Fin (m' + 1)) = ⟨(m' + 1) - 1, by omega⟩ from Fin.ext (by simp),
      unitIntervalGaps_last y hm]
  rw [hlast, htel m' y, show (0 : Fin (m' + 1)) = ⟨0, hm⟩ from Fin.ext rfl, hy0]
  ring

/-- On `threeGapUnitSorted θ hN hinj`, `unitIntervalGaps` agrees with `threeGapUnitDist`. -/
theorem unitIntervalGaps_threeGapUnitSorted (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    unitIntervalGaps (threeGapUnitSorted θ hN hinj) i = threeGapUnitDist θ hN hinj i := by
  rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp i.isLt) with hi | hi
  · rw [unitIntervalGaps_of_lt _ hi, threeGapUnitDist_of_lt θ hN hinj hi]
  · have hil : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hil, unitIntervalGaps_last _ (by omega), threeGapUnitDist_last]

/-- Predicate expressing that `y : Fin m → ℝ` is an SSH-`n` model: `2 ≤ n`, `m = k * n` with
`1 ≤ k`, `y` is strictly increasing in `[0, 1)` with `y 0 = 0`, its `unitIntervalGaps` are
`n`-periodic, and `{unitIntervalGaps y i : i < n}` is not a singleton. -/
def IsSSHModel (n : ℕ) {m : ℕ} (y : Fin m → ℝ) : Prop :=
  2 ≤ n ∧
  (∃ k : ℕ, 1 ≤ k ∧ m = k * n ∧
    (∀ i : Fin m, ∀ j : ℕ, i.1 < n → j < k → ∀ (hm : i.1 + j * n < m),
      unitIntervalGaps y ⟨i.1 + j * n, hm⟩ = unitIntervalGaps y i)) ∧
  StrictMono y ∧
  (∀ i : Fin m, 0 ≤ y i ∧ y i < 1) ∧
  (∃ hm : 0 < m, y ⟨0, hm⟩ = 0) ∧
  (∃ a b : Fin m, a.1 < n ∧ b.1 < n ∧ unitIntervalGaps y a ≠ unitIntervalGaps y b)

/-- Characterization of `IsSSHModel`. -/
theorem isSSHModel_iff (n : ℕ) {m : ℕ} (y : Fin m → ℝ) :
    IsSSHModel n y ↔
      2 ≤ n ∧
      (∃ k : ℕ, 1 ≤ k ∧ m = k * n ∧
        (∀ i : Fin m, ∀ j : ℕ, i.1 < n → j < k → ∀ (hm : i.1 + j * n < m),
          unitIntervalGaps y ⟨i.1 + j * n, hm⟩ = unitIntervalGaps y i)) ∧
      StrictMono y ∧
      (∀ i : Fin m, 0 ≤ y i ∧ y i < 1) ∧
      (∃ hm : 0 < m, y ⟨0, hm⟩ = 0) ∧
      (∃ a b : Fin m, a.1 < n ∧ b.1 < n ∧ unitIntervalGaps y a ≠ unitIntervalGaps y b) := by
  rw [IsSSHModel]

end SSHDefinitions

section PeriodicPartitionHelpers

private noncomputable def sshPeriodLen {m : ℕ} (y : Fin m → ℝ) (n : ℕ) (hn : n ≤ m) : ℝ :=
  ∑ s : Fin n, unitIntervalGaps y ⟨s.1, lt_of_lt_of_le s.isLt hn⟩

private noncomputable def sshPrefixGap {m : ℕ} (y : Fin m → ℝ) (n : ℕ) (hn : n ≤ m)
    (t : ℕ) : ℝ :=
  ∑ s : Fin n, if s.1 < t then unitIntervalGaps y ⟨s.1, lt_of_lt_of_le s.isLt hn⟩ else 0

private lemma sshPrefixGap_zero {m : ℕ} (y : Fin m → ℝ) (n : ℕ) (hn : n ≤ m) :
    sshPrefixGap y n hn 0 = 0 := by
  simp [sshPrefixGap]

private lemma sshPrefixGap_eq_periodLen {m : ℕ} (y : Fin m → ℝ) (n : ℕ) (hn : n ≤ m) :
    sshPrefixGap y n hn n = sshPeriodLen y n hn := by
  rw [sshPrefixGap, sshPeriodLen]
  exact Finset.sum_congr rfl fun s _ ↦ ite_eq_left s.isLt

private lemma sshPrefixGap_succ {m : ℕ} (y : Fin m → ℝ) (n : ℕ) (hn : n ≤ m)
    {t : ℕ} (ht : t < n) :
    sshPrefixGap y n hn (t + 1) =
      sshPrefixGap y n hn t + unitIntervalGaps y ⟨t, lt_of_lt_of_le ht hn⟩ := by
  rw [sshPrefixGap, sshPrefixGap]
  have hterm : ∀ s : Fin n,
      (if s.1 < t + 1 then unitIntervalGaps y ⟨s.1, lt_of_lt_of_le s.isLt hn⟩ else 0) =
      (if s.1 < t then unitIntervalGaps y ⟨s.1, lt_of_lt_of_le s.isLt hn⟩ else 0) +
      (if s = ⟨t, ht⟩ then unitIntervalGaps y ⟨s.1, lt_of_lt_of_le s.isLt hn⟩ else 0) := by
    intro s
    by_cases hst : s.1 < t
    · have hne : s ≠ ⟨t, ht⟩ := fun h ↦ hst.ne (congrArg Fin.val h)
      rw [ite_eq_left (by omega), ite_eq_left hst, ite_eq_right hne, add_zero]
    · by_cases heq : s.1 = t
      · rw [ite_eq_left (by omega), ite_eq_right hst, ite_eq_left (Fin.ext heq), zero_add]
      · have hne : s ≠ ⟨t, ht⟩ := fun h ↦ heq (congrArg Fin.val h)
        rw [ite_eq_right (by omega), ite_eq_right hst, ite_eq_right hne, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sshPrefixGap_nonneg {m : ℕ} {y : Fin m → ℝ} (n : ℕ) (hn : n ≤ m)
    (hd : ∀ i : Fin m, 0 < unitIntervalGaps y i) (t : ℕ) :
    0 ≤ sshPrefixGap y n hn t := by
  rw [sshPrefixGap]
  exact Finset.sum_nonneg fun s _ ↦ by split_ifs; exacts [(hd _).le, le_rfl]

private lemma sshPrefixGap_lt_periodLen {m : ℕ} {y : Fin m → ℝ} (n : ℕ) (hn : n ≤ m)
    (hd : ∀ i : Fin m, 0 < unitIntervalGaps y i) {t : ℕ} (ht : t < n) :
    sshPrefixGap y n hn t < sshPeriodLen y n hn := by
  rw [sshPrefixGap, sshPeriodLen]
  refine Finset.sum_lt_sum (fun s _ ↦ by split_ifs; exacts [le_rfl, (hd _).le])
    ⟨⟨t, ht⟩, Finset.mem_univ _, ?_⟩
  rw [ite_eq_right (lt_irrefl t)]
  exact hd _

private lemma ssh_k_mul_periodLen_eq_one {m n k : ℕ} {y : Fin m → ℝ}
    (hn2 : 2 ≤ n) (hk : 1 ≤ k) (hm : m = k * n) (hy0 : y ⟨0, by nlinarith⟩ = 0)
    (hper : ∀ i : Fin m, ∀ j : ℕ, i.1 < n → j < k → ∀ (hm' : i.1 + j * n < m),
      unitIntervalGaps y ⟨i.1 + j * n, hm'⟩ = unitIntervalGaps y i) :
    (k : ℝ) * sshPeriodLen y n (by nlinarith) = 1 := by
  have hn_le : n ≤ m := by nlinarith
  let e : Fin k × Fin n ≃ Fin m :=
    { toFun := fun p ↦ ⟨p.2.1 + p.1.1 * n, by nlinarith [p.1.isLt, p.2.isLt]⟩
      invFun := fun i ↦
        (⟨i.1 / n, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hm]; exact i.isLt)⟩,
          ⟨i.1 % n, Nat.mod_lt i.1 (by omega)⟩)
      left_inv := fun ⟨j, s⟩ ↦ by
        ext <;> dsimp only
        · rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt s.isLt, zero_add]
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
      right_inv := fun i ↦ by ext; dsimp only; rw [add_comm, Nat.mul_comm, Nat.div_add_mod] }
  have hsum : ∑ i : Fin m, unitIntervalGaps y i = (k : ℝ) * sshPeriodLen y n hn_le := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ j : Fin k,
        ∑ s : Fin n, unitIntervalGaps y (e (j, s)) = sshPeriodLen y n hn_le := fun j ↦ by
      rw [sshPeriodLen]
      exact Finset.sum_congr rfl fun s _ ↦
        hper ⟨s.1, lt_of_lt_of_le s.isLt hn_le⟩ j.1 s.isLt j.isLt _
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← hsum, sum_unitIntervalGaps (by nlinarith) hy0]

private lemma ssh_point_eq_mul_add_prefix {m n k : ℕ} {y : Fin m → ℝ}
    (hn2 : 2 ≤ n) (hk : 1 ≤ k) (hm : m = k * n) (hy0 : y ⟨0, by nlinarith⟩ = 0)
    (hper : ∀ i : Fin m, ∀ j : ℕ, i.1 < n → j < k → ∀ (hm' : i.1 + j * n < m),
      unitIntervalGaps y ⟨i.1 + j * n, hm'⟩ = unitIntervalGaps y i)
    {u : ℕ} (hu : u < m) :
    y ⟨u, hu⟩ = ((u / n : ℕ) : ℝ) * sshPeriodLen y n (by nlinarith) +
      sshPrefixGap y n (by nlinarith) (u % n) := by
  have hn_le : n ≤ m := by nlinarith
  induction u with
  | zero =>
    rw [Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_mul, zero_add, sshPrefixGap_zero, hy0]
  | succ u ih =>
    have hu0 : u < m := Nat.lt_of_succ_lt hu
    have hstep := unitIntervalGaps_of_lt y (i := ⟨u, hu0⟩) hu
    have hy_succ : y ⟨u + 1, hu⟩ = y ⟨u, hu0⟩ + unitIntervalGaps y ⟨u, hu0⟩ := by linarith
    have hq_lt : u / n < k := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hm]; exact hu0)
    have hr_lt : u % n < n := Nat.mod_lt u (by omega)
    have hmod_eq : u % n + (u / n) * n = u := by rw [add_comm, mul_comm, Nat.div_add_mod]
    have hm_sub : u % n + (u / n) * n < m := by rw [hmod_eq]; exact hu0
    have hgap_eq : unitIntervalGaps y ⟨u, hu0⟩ =
        unitIntervalGaps y ⟨u % n, lt_of_lt_of_le hr_lt hn_le⟩ := by
      rw [show (⟨u, hu0⟩ : Fin m) = ⟨u % n + (u / n) * n, hm_sub⟩ from Fin.ext hmod_eq.symm]
      exact hper ⟨u % n, lt_of_lt_of_le hr_lt hn_le⟩ (u / n) hr_lt hq_lt hm_sub
    rw [hy_succ, ih hu0, hgap_eq]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr_lt) with hlt | heq
    · have hdecomp : u + 1 = (u % n + 1) + n * (u / n) := by have := Nat.div_add_mod u n; omega
      have hdiv : (u + 1) / n = u / n := by
        rw [hdecomp, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
      have hmod : (u + 1) % n = u % n + 1 := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod, sshPrefixGap_succ y n hn_le hr_lt]
      ring
    · have heq' : u % n + 1 = n := heq
      have hdecomp : u + 1 = n * (u / n + 1) := by
        calc
          u + 1 = n * (u / n) + u % n + 1 := by rw [Nat.div_add_mod u n]
          _ = n * (u / n) + n := by rw [add_assoc, heq']
          _ = n * (u / n + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have hdiv : (u + 1) / n = u / n + 1 := by rw [hdecomp, Nat.mul_div_right _ (by omega)]
      have hmod : (u + 1) % n = 0 := by rw [hdecomp, Nat.mul_mod_right]
      have hsum : sshPrefixGap y n hn_le (u % n) +
          unitIntervalGaps y ⟨u % n, lt_of_lt_of_le hr_lt hn_le⟩ = sshPeriodLen y n hn_le := by
        rw [← sshPrefixGap_succ y n hn_le hr_lt, heq', sshPrefixGap_eq_periodLen]
      have hcast : ((u / n + 1 : ℕ) : ℝ) = (u / n : ℕ) + 1 := by push_cast; ring
      rw [hdiv, hmod, sshPrefixGap_zero, hcast]
      linarith [hsum]

private lemma periodLen_pos {k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hL : (k : ℝ) * L = 1) : 0 < L := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith

private lemma fract_natCast_mul_add {k : ℕ} {L : ℝ} (hk : 1 ≤ k) (hL : (k : ℝ) * L = 1)
    (c : ℝ) (hc0 : 0 ≤ c) (hcL : c < L) (a : ℕ) :
    Int.fract ((a : ℝ) * L + c) = ((a % k : ℕ) : ℝ) * L + c := by
  have hLpos : 0 < L := periodLen_pos hk hL
  have hle_k : ((a % k : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast Nat.mod_lt a hk
  have hmul_le := mul_le_mul_of_nonneg_right hle_k hLpos.le
  have h0 : 0 ≤ ((a % k : ℕ) : ℝ) * L + c :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hLpos.le) hc0
  refine Int.fract_eq_iff.mpr ⟨h0, by linarith, ((a / k : ℕ) : ℤ), ?_⟩
  have hdivR : (a : ℝ) = (k : ℝ) * ((a / k : ℕ) : ℝ) + ((a % k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod a k).symm
  rw [hdivR, Int.cast_natCast]
  linear_combination ((a / k : ℕ) : ℝ) * hL

private lemma eq_of_natCast_mul_add_eq {L c₁ c₂ : ℝ} (hL : 0 < L)
    (hc1 : 0 ≤ c₁ ∧ c₁ < L) (hc2 : 0 ≤ c₂ ∧ c₂ < L) {q₁ q₂ : ℕ}
    (heq : (q₁ : ℝ) * L + c₁ = (q₂ : ℝ) * L + c₂) :
    q₁ = q₂ ∧ c₁ = c₂ := by
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · have := mul_le_mul_of_nonneg_right (show (q₁ : ℝ) + 1 ≤ q₂ by exact_mod_cast hlt) hL.le
      linarith
    · rfl
    · have := mul_le_mul_of_nonneg_right (show (q₂ : ℝ) + 1 ≤ q₁ by exact_mod_cast hgt) hL.le
      linarith
  subst hq
  exact ⟨rfl, by linarith⟩

private lemma ssh_zero_rem_absurd {m n k : ℕ} {y : Fin m → ℝ} {θ L d₀ : ℝ}
    (hN : 2 ≤ m) (hn2 : 2 ≤ n) (hk : 1 ≤ k) (hm : m = k * n)
    (hL_def : sshPeriodLen y n (by nlinarith) = L)
    (hd0_def : unitIntervalGaps y ⟨0, by omega⟩ = d₀)
    (hy0 : y ⟨0, by omega⟩ = 0) (hd : ∀ i : Fin m, 0 < unitIntervalGaps y i)
    (hper : ∀ i : Fin m, ∀ j : ℕ, i.1 < n → j < k → ∀ (hm' : i.1 + j * n < m),
      unitIntervalGaps y ⟨i.1 + j * n, hm'⟩ = unitIntervalGaps y i)
    (himg : y ⟨1, by omega⟩ ∈ Finset.univ.image (unitOrbitPt θ m))
    {q : ℕ} (hθ : θ = (q : ℝ) * L) :
    False := by
  have hL : (k : ℝ) * L = 1 := hL_def ▸ ssh_k_mul_periodLen_eq_one hn2 hk hm hy0 hper
  have hLpos : 0 < L := periodLen_pos hk hL
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
  have hj_eq : unitOrbitPt θ m j = (((j.1 * q) % k : ℕ) : ℝ) * L + 0 := by
    rw [unitOrbitPt_def, hθ,
      show (j.1 : ℝ) * ((q : ℝ) * L) = ((j.1 * q : ℕ) : ℝ) * L + 0 by push_cast; ring]
    exact fract_natCast_mul_add hk hL 0 le_rfl hLpos (j.1 * q)
  have hy1 : y ⟨1, by omega⟩ = (0 : ℕ) * L + d₀ := by
    have hpt := ssh_point_eq_mul_add_prefix hn2 hk hm hy0 hper (u := 1) (by omega)
    rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hL_def,
      sshPrefixGap_succ y n (by nlinarith) (by omega), sshPrefixGap_zero, zero_add, hd0_def] at hpt
    exact hpt
  have hd0_pos : 0 < d₀ := hd0_def ▸ hd ⟨0, by omega⟩
  have hd0_lt : d₀ < L := by
    have hlt := sshPrefixGap_lt_periodLen n (by nlinarith) hd (t := 1) (by omega)
    rwa [sshPrefixGap_succ y n (by nlinarith) (by omega), sshPrefixGap_zero, zero_add,
      hd0_def, hL_def] at hlt
  have hrem := (eq_of_natCast_mul_add_eq hLpos ⟨le_rfl, hLpos⟩
    ⟨hd0_pos.le, hd0_lt⟩ (hj_eq.symm.trans (hj.trans hy1))).2
  linarith

private lemma ssh_two_mul_rem_eq_absurd {m n k : ℕ} {y : Fin m → ℝ} {θ L c₀ cStar : ℝ}
    (hn2 : 2 ≤ n) (hk : 1 ≤ k) (hm : m = k * n)
    (hL_def : sshPeriodLen y n (by nlinarith) = L) (hy0 : y ⟨0, by nlinarith⟩ = 0)
    (hper : ∀ i : Fin m, ∀ j : ℕ, i.1 < n → j < k → ∀ (hm' : i.1 + j * n < m),
      unitIntervalGaps y ⟨i.1 + j * n, hm'⟩ = unitIntervalGaps y i)
    {q₀ : ℕ} (hθ : θ = (q₀ : ℝ) * L + c₀) (hc₀_nn : 0 ≤ c₀) (hc₀_half : 2 * c₀ = L)
    (hcStar_nn : 0 ≤ cStar) (hcStar_lt : cStar < L) (hcStar_ne0 : cStar ≠ 0)
    (hcStar_ne : cStar ≠ c₀) (hmem : cStar ∈ Finset.univ.image (unitOrbitPt θ m)) :
    False := by
  have hL : (k : ℝ) * L = 1 := hL_def ▸ ssh_k_mul_periodLen_eq_one hn2 hk hm hy0 hper
  have hLpos : 0 < L := periodLen_pos hk hL
  have hc₀_lt : c₀ < L := by linarith
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
  rcases Nat.even_or_odd j.1 with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hfr : unitOrbitPt θ m j = (((j.1 * q₀ + t) % k : ℕ) : ℝ) * L + 0 := by
      rw [unitOrbitPt_def, show (j.1 : ℝ) * θ = ((j.1 * q₀ + t : ℕ) : ℝ) * L + 0 by
        rw [hθ, ht]; push_cast; linear_combination (t : ℝ) * hc₀_half]
      exact fract_natCast_mul_add hk hL 0 le_rfl hLpos _
    have heq : (((j.1 * q₀ + t) % k : ℕ) : ℝ) * L + 0 = (0 : ℕ) * L + cStar := by
      rw [← hfr, hj, Nat.cast_zero, zero_mul, zero_add]
    exact hcStar_ne0 (eq_of_natCast_mul_add_eq hLpos ⟨le_rfl, hLpos⟩
      ⟨hcStar_nn, hcStar_lt⟩ heq).2.symm
  · have hfr : unitOrbitPt θ m j = (((j.1 * q₀ + t) % k : ℕ) : ℝ) * L + c₀ := by
      rw [unitOrbitPt_def, show (j.1 : ℝ) * θ = ((j.1 * q₀ + t : ℕ) : ℝ) * L + c₀ by
        rw [hθ, ht]; push_cast; linear_combination (t : ℝ) * hc₀_half]
      exact fract_natCast_mul_add hk hL c₀ hc₀_nn hc₀_lt _
    have heq : (((j.1 * q₀ + t) % k : ℕ) : ℝ) * L + c₀ = (0 : ℕ) * L + cStar := by
      rw [← hfr, hj, Nat.cast_zero, zero_mul, zero_add]
    exact hcStar_ne (eq_of_natCast_mul_add_eq hLpos ⟨hc₀_nn, hc₀_lt⟩
      ⟨hcStar_nn, hcStar_lt⟩ heq).2.symm

private lemma fin2_eq (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | v, hv⟩
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)
  · omega

private lemma fin3_eq (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨_ | _ | _ | v, hv⟩
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Fin.ext rfl))
  · omega

end PeriodicPartitionHelpers

section SSH2Proposition

private lemma ssh2_gt_one_core {θ : ℝ} {N k : ℕ} {y : Fin N → ℝ} {L d₀ d₁ : ℝ}
    (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hNk : N = k * 2) (hk_gt : 1 < k)
    (hL_def : sshPeriodLen y 2 (by nlinarith) = L)
    (hd0_def : unitIntervalGaps y ⟨0, by omega⟩ = d₀)
    (hd1_def : unitIntervalGaps y ⟨1, by omega⟩ = d₁)
    (hd_pos : ∀ i : Fin N, 0 < unitIntervalGaps y i) (hy0 : y ⟨0, by omega⟩ = 0)
    (hper : ∀ i : Fin N, ∀ j : ℕ, i.1 < 2 → j < k → ∀ (hm' : i.1 + j * 2 < N),
      unitIntervalGaps y ⟨i.1 + j * 2, hm'⟩ = unitIntervalGaps y i)
    (hd0_ne_d1 : d₀ ≠ d₁) (hθ_mem : θ ∈ Finset.univ.image y)
    (himg : ∀ j : Fin N, unitOrbitPt θ N j ∈ Finset.univ.image y)
    (himg_y : ∀ r : Fin N, y r ∈ Finset.univ.image (unitOrbitPt θ N)) :
    False := by
  have hL : (k : ℝ) * L = 1 := hL_def ▸ ssh_k_mul_periodLen_eq_one (by omega) hk1 hNk hy0 hper
  have hLpos : 0 < L := periodLen_pos hk1 hL
  have hL_eq : L = d₀ + d₁ := by
    rw [← hL_def, ← hd0_def, ← hd1_def, sshPeriodLen, Fin.sum_univ_two]; rfl
  have hd0_pos : 0 < d₀ := hd0_def ▸ hd_pos ⟨0, by omega⟩
  have hd1_pos : 0 < d₁ := hd1_def ▸ hd_pos ⟨1, by omega⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hθ_mem
  have hr₀_eq := ssh_point_eq_mul_add_prefix (by omega) hk1 hNk hy0 hper (u := r₀.1) r₀.isLt
  rw [show (⟨r₀.1, r₀.isLt⟩ : Fin N) = r₀ from Fin.ext rfl, hr₀, hL_def] at hr₀_eq
  rcases Nat.mod_two_eq_zero_or_one r₀.1 with hr_mod | hr_mod
  · rw [hr_mod, sshPrefixGap_zero, add_zero] at hr₀_eq
    exact ssh_zero_rem_absurd hN (by omega) hk1 hNk hL_def hd0_def hy0 hd_pos hper
      (himg_y ⟨1, by omega⟩) hr₀_eq
  · rw [hr_mod, sshPrefixGap_succ y 2 (by nlinarith) (by omega), sshPrefixGap_zero,
      zero_add, hd0_def] at hr₀_eq
    obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp (himg ⟨2, by omega⟩)
    have hr₂_eq := ssh_point_eq_mul_add_prefix (by omega) hk1 hNk hy0 hper (u := r₂.1) r₂.isLt
    rw [show (⟨r₂.1, r₂.isLt⟩ : Fin N) = r₂ from Fin.ext rfl, hL_def] at hr₂_eq
    have hrem₂_bd : 0 ≤ sshPrefixGap y 2 (by nlinarith) (r₂.1 % 2) ∧
        sshPrefixGap y 2 (by nlinarith) (r₂.1 % 2) < L :=
      ⟨sshPrefixGap_nonneg 2 (by nlinarith) hd_pos _,
        hL_def ▸ sshPrefixGap_lt_periodLen 2 (by nlinarith) hd_pos (Nat.mod_lt _ (by omega))⟩
    have hrem₂_cases : sshPrefixGap y 2 (by nlinarith) (r₂.1 % 2) = 0 ∨
        sshPrefixGap y 2 (by nlinarith) (r₂.1 % 2) = d₀ := by
      rcases Nat.mod_two_eq_zero_or_one r₂.1 with hm2 | hm2
      · rw [hm2, sshPrefixGap_zero]; exact Or.inl rfl
      · rw [hm2, sshPrefixGap_succ y 2 (by nlinarith) (by omega), sshPrefixGap_zero, zero_add,
          hd0_def]; exact Or.inr rfl
    rcases lt_or_gt_of_ne hd0_ne_d1 with hlt | hgt
    · have h2d_lt : 2 * d₀ < L := by linarith
      have hfr2 : unitOrbitPt θ N ⟨2, by omega⟩ =
          (((2 * (r₀.1 / 2)) % k : ℕ) : ℝ) * L + 2 * d₀ := by
        rw [unitOrbitPt_def]; dsimp only
        rw [Nat.cast_ofNat, show (2 : ℝ) * θ = ((2 * (r₀.1 / 2) : ℕ) : ℝ) * L + 2 * d₀ by
          rw [hr₀_eq]; push_cast; ring]
        exact fract_natCast_mul_add hk1 hL (2 * d₀) (by linarith) h2d_lt _
      rw [← hr₂, hr₂_eq] at hfr2
      have hrem := (eq_of_natCast_mul_add_eq hLpos ⟨by linarith, h2d_lt⟩ hrem₂_bd hfr2.symm).2
      rcases hrem₂_cases with h0 | hd0' <;> linarith
    · have hdiff_pos : 0 < d₀ - d₁ := by linarith
      have hdiff_lt : d₀ - d₁ < L := by linarith
      have hfr2 : unitOrbitPt θ N ⟨2, by omega⟩ =
          (((2 * (r₀.1 / 2) + 1) % k : ℕ) : ℝ) * L + (d₀ - d₁) := by
        rw [unitOrbitPt_def]; dsimp only
        rw [Nat.cast_ofNat, show (2 : ℝ) * θ = ((2 * (r₀.1 / 2) + 1 : ℕ) : ℝ) * L + (d₀ - d₁) by
          rw [hr₀_eq]; push_cast; linarith]
        exact fract_natCast_mul_add hk1 hL (d₀ - d₁) hdiff_pos.le hdiff_lt _
      rw [← hr₂, hr₂_eq] at hfr2
      have hrem := (eq_of_natCast_mul_add_eq hLpos ⟨hdiff_pos.le, hdiff_lt⟩ hrem₂_bd hfr2.symm).2
      rcases hrem₂_cases with h0 | hd0' <;> linarith

private lemma ssh2_gaps {θ : ℝ} (hN : 2 ≤ 2) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hinj : Function.Injective (unitOrbitPt θ 2)) :
    unitIntervalGaps (threeGapUnitSorted θ hN hinj) 0 = θ ∧
      unitIntervalGaps (threeGapUnitSorted θ hN hinj) 1 = 1 - θ := by
  let s : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else θ
  have hθ_fract : Int.fract θ = θ := Int.fract_eq_self.mpr ⟨hθ0.le, hθ1⟩
  have hs : StrictMono s := fun a b hab ↦ by
    rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;>
      first | exact absurd hab (by decide) | simp [s, hθ0]
  have himg : Finset.univ.image s = Finset.univ.image (unitOrbitPt θ 2) := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨i, rfl⟩ <;> rcases fin2_eq i with rfl | rfl
    · exact ⟨0, by simp [s, unitOrbitPt_def]⟩
    · exact ⟨1, by simp [s, unitOrbitPt_def, hθ_fract]⟩
    · exact ⟨0, by simp [s, unitOrbitPt_def]⟩
    · exact ⟨1, by simp [s, unitOrbitPt_def, hθ_fract]⟩
  have hsort := threeGapUnitSorted_eq_of_strictMono_of_image_eq hN hinj hs himg
  refine ⟨?_, ?_⟩
  · rw [unitIntervalGaps_of_lt _ (i := (0 : Fin 2)) (by decide), hsort]
    change (if (1 : Fin 2) = 0 then 0 else θ) - (if (0 : Fin 2) = 0 then 0 else θ) = θ
    simp
  · rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from Fin.ext rfl, unitIntervalGaps_last _ (by omega),
      hsort]
    change 1 - (if (1 : Fin 2) = 0 then 0 else θ) = 1 - θ
    simp

/-- Exact characterization of SSH-2 three-gap orbits: `threeGapUnitSorted θ hN hinj` is an
SSH-2 model if and only if `N = 2` and `θ ≠ 1 / 2`. -/
theorem prop_ssh2_iff {θ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    IsSSHModel 2 (threeGapUnitSorted θ hN hinj) ↔ N = 2 ∧ θ ≠ 1 / 2 := by
  have hθ_fract : Int.fract θ = θ := Int.fract_eq_self.mpr ⟨hθ0.le, hθ1⟩
  constructor
  · intro hssh
    rw [isSSHModel_iff] at hssh
    rcases hssh with ⟨_, ⟨k, hk1, hNk, hper⟩, hy_mono, hy_bd, ⟨hm, hy0⟩, hns⟩
    have hd_pos : ∀ i : Fin N, 0 < unitIntervalGaps (threeGapUnitSorted θ hN hinj) i :=
      fun i ↦ unitIntervalGaps_pos hy_mono (fun j ↦ (hy_bd j).2) i
    rcases eq_or_lt_of_le hk1 with hk_eq | hk_gt
    · subst hk_eq
      obtain rfl : N = 2 := by omega
      refine ⟨rfl, ?_⟩
      obtain ⟨hd0, hd1⟩ := ssh2_gaps hN hθ0 hθ1 hinj
      rcases hns with ⟨a, b, _, _, hab⟩
      intro hhalf
      rcases fin2_eq a with ha' | ha' <;> rcases fin2_eq b with hb' | hb' <;>
        rw [ha', hb'] at hab
      · exact hab rfl
      · apply hab; rw [hd0, hd1, hhalf]; norm_num
      · apply hab; rw [hd0, hd1, hhalf]; norm_num
      · exact hab rfl
    · exfalso
      rcases hns with ⟨a, b, ha, hb, hab⟩
      have hd0_ne_d1 :
          unitIntervalGaps (threeGapUnitSorted θ hN hinj) ⟨0, by omega⟩ ≠
            unitIntervalGaps (threeGapUnitSorted θ hN hinj) ⟨1, by omega⟩ := by
        have hfin2 : ∀ c : Fin N, c.1 < 2 → c = ⟨0, by omega⟩ ∨ c = ⟨1, by omega⟩ :=
          fun c hc ↦ by
            rcases Nat.eq_zero_or_pos c.1 with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext (by dsimp; omega))
        rcases hfin2 a ha with ha_eq | ha_eq <;> rcases hfin2 b hb with hb_eq | hb_eq <;>
          rw [ha_eq, hb_eq] at hab
        · exact absurd rfl hab
        · exact hab
        · exact hab.symm
        · exact absurd rfl hab
      have hθ_mem : θ ∈ Finset.univ.image (threeGapUnitSorted θ hN hinj) := by
        rw [image_threeGapUnitSorted]
        refine Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [unitOrbitPt_def, hθ_fract]
      exact ssh2_gt_one_core hN hk1 hNk hk_gt rfl rfl rfl hd_pos hy0 hper hd0_ne_d1 hθ_mem
        (fun j ↦ unitOrbitPt_mem_image_sorted θ hN hinj j)
        (fun r ↦ threeGapUnitSorted_mem_image θ hN hinj r)
  · rintro ⟨rfl, hne⟩
    rw [isSSHModel_iff]
    obtain ⟨hd0, hd1⟩ := ssh2_gaps hN hθ0 hθ1 hinj
    refine ⟨le_rfl, ⟨1, le_rfl, by omega, ?_⟩, strictMono_threeGapUnitSorted θ hN hinj,
      fun i ↦ ⟨threeGapUnitSorted_nonneg θ hN hinj i, threeGapUnitSorted_lt_one θ hN hinj i⟩,
      ⟨by omega, threeGapUnitSorted_zero θ hN hinj⟩, 0, 1, by decide, by decide, ?_⟩
    · intro i j _ hj hm'
      obtain rfl : j = 0 := by omega
      rw [show (⟨i.1 + 0 * 2, hm'⟩ : Fin 2) = i from Fin.ext (by simp)]
    · rw [hd0, hd1]
      intro heq
      exact hne (by linarith)

end SSH2Proposition

section SSH3Proposition

private lemma ssh3_ne_half {θ : ℝ} (hinj : Function.Injective (unitOrbitPt θ 3)) :
    θ ≠ 1 / 2 := by
  intro hhalf
  have h02 : unitOrbitPt θ 3 0 = unitOrbitPt θ 3 2 := by simp [unitOrbitPt_def, hhalf]
  exact absurd (congrArg Fin.val (hinj h02)) (by decide)

private lemma ssh3_gaps_of_pts {θ a₁ a₂ : ℝ} (hN : 2 ≤ 3) (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂)
    (hinj : Function.Injective (unitOrbitPt θ 3))
    (h1 : unitOrbitPt θ 3 1 = a₁ ∧ unitOrbitPt θ 3 2 = a₂ ∨
      unitOrbitPt θ 3 1 = a₂ ∧ unitOrbitPt θ 3 2 = a₁) :
    unitIntervalGaps (threeGapUnitSorted θ hN hinj) 0 = a₁ ∧
      unitIntervalGaps (threeGapUnitSorted θ hN hinj) 1 = a₂ - a₁ ∧
      unitIntervalGaps (threeGapUnitSorted θ hN hinj) 2 = 1 - a₂ := by
  let s : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then a₁ else a₂
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hs : StrictMono s := fun a b hab ↦ by
    rcases fin3_eq a with rfl | rfl | rfl <;> rcases fin3_eq b with rfl | rfl | rfl <;>
      first | exact absurd hab (by decide) | (simp [s, h10, h20, h21]; linarith)
  have himg : Finset.univ.image s = Finset.univ.image (unitOrbitPt θ 3) := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases h1 with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ <;> constructor <;> rintro ⟨i, rfl⟩ <;>
      rcases fin3_eq i with rfl | rfl | rfl
    · exact ⟨0, by simp [s, unitOrbitPt_def]⟩
    · exact ⟨1, by simp [s, ho1]⟩
    · exact ⟨2, by simp [s, ho2]⟩
    · exact ⟨0, by simp [s, unitOrbitPt_def]⟩
    · exact ⟨1, by simp [s, ho1]⟩
    · exact ⟨2, by simp [s, ho2]⟩
    · exact ⟨0, by simp [s, unitOrbitPt_def]⟩
    · exact ⟨2, by simp [s, ho2]⟩
    · exact ⟨1, by simp [s, ho1]⟩
    · exact ⟨0, by simp [s, unitOrbitPt_def]⟩
    · exact ⟨2, by simp [s, ho1]⟩
    · exact ⟨1, by simp [s, ho2]⟩
  have hsort := threeGapUnitSorted_eq_of_strictMono_of_image_eq hN hinj hs himg
  refine ⟨?_, ?_, ?_⟩
  · rw [unitIntervalGaps_of_lt _ (i := (0 : Fin 3)) (by decide), hsort]
    change (if (1 : Fin 3) = 0 then 0 else if (1 : Fin 3) = 1 then a₁ else a₂) -
      (if (0 : Fin 3) = 0 then 0 else if (0 : Fin 3) = 1 then a₁ else a₂) = a₁
    simp [h10]
  · rw [unitIntervalGaps_of_lt _ (i := (1 : Fin 3)) (by decide), hsort]
    change (if (2 : Fin 3) = 0 then 0 else if (2 : Fin 3) = 1 then a₁ else a₂) -
      (if (1 : Fin 3) = 0 then 0 else if (1 : Fin 3) = 1 then a₁ else a₂) = a₂ - a₁
    simp [h10, h20, h21]
  · rw [show (2 : Fin 3) = ⟨3 - 1, by omega⟩ from Fin.ext rfl, unitIntervalGaps_last _ (by omega),
      hsort]
    change 1 - (if (2 : Fin 3) = 0 then 0 else if (2 : Fin 3) = 1 then a₁ else a₂) = 1 - a₂
    simp [h20, h21]

private lemma ssh3_gaps_of_lt_half {θ : ℝ} (hN : 2 ≤ 3) (hθ0 : 0 < θ) (hθ_half : θ < 1 / 2)
    (hinj : Function.Injective (unitOrbitPt θ 3)) :
    unitIntervalGaps (threeGapUnitSorted θ hN hinj) 0 = θ ∧
      unitIntervalGaps (threeGapUnitSorted θ hN hinj) 1 = θ ∧
      unitIntervalGaps (threeGapUnitSorted θ hN hinj) 2 = 1 - 2 * θ := by
  have hfr2 : Int.fract ((2 : ℝ) * θ) = 2 * θ := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have ho1 : unitOrbitPt θ 3 1 = θ := by
    rw [unitOrbitPt_def]; simp [Int.fract_eq_self.mpr ⟨hθ0.le, by linarith⟩]
  have ho2 : unitOrbitPt θ 3 2 = 2 * θ := by
    rw [unitOrbitPt_def]; simp [hfr2]
  have h := ssh3_gaps_of_pts (a₁ := θ) (a₂ := 2 * θ) hN hθ0 (by linarith) hinj (Or.inl ⟨ho1, ho2⟩)
  exact ⟨h.1, by linarith [h.2.1], h.2.2⟩

private lemma ssh3_gaps_of_half_lt {θ : ℝ} (hN : 2 ≤ 3) (hθ_half : 1 / 2 < θ) (hθ1 : θ < 1)
    (hinj : Function.Injective (unitOrbitPt θ 3)) :
    unitIntervalGaps (threeGapUnitSorted θ hN hinj) 0 = 2 * θ - 1 ∧
      unitIntervalGaps (threeGapUnitSorted θ hN hinj) 1 = 1 - θ ∧
      unitIntervalGaps (threeGapUnitSorted θ hN hinj) 2 = 1 - θ := by
  have hfr2 : Int.fract ((2 : ℝ) * θ) = 2 * θ - 1 := by
    refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, 1, ?_⟩; push_cast; ring
  have ho1 : unitOrbitPt θ 3 1 = θ := by
    rw [unitOrbitPt_def]; simp [Int.fract_eq_self.mpr ⟨by linarith, hθ1⟩]
  have ho2 : unitOrbitPt θ 3 2 = 2 * θ - 1 := by
    rw [unitOrbitPt_def]; simp [hfr2]
  have h := ssh3_gaps_of_pts (a₁ := 2 * θ - 1) (a₂ := θ) hN (by linarith) (by linarith) hinj
    (Or.inr ⟨ho1, ho2⟩)
  exact ⟨h.1, by linarith [h.2.1], h.2.2⟩

private lemma ssh3_gt_one_core {θ : ℝ} {N k : ℕ} {y : Fin N → ℝ} {L d₀ d₁ d₂ : ℝ}
    (hk1 : 1 ≤ k) (hNk : N = k * 3) (hk_gt : 1 < k)
    (hL_def : sshPeriodLen y 3 (by nlinarith) = L)
    (hd0_def : unitIntervalGaps y ⟨0, by nlinarith⟩ = d₀)
    (hd1_def : unitIntervalGaps y ⟨1, by nlinarith⟩ = d₁)
    (hd2_def : unitIntervalGaps y ⟨2, by nlinarith⟩ = d₂)
    (hd_pos : ∀ i : Fin N, 0 < unitIntervalGaps y i) (hy0 : y ⟨0, by nlinarith⟩ = 0)
    (hper : ∀ i : Fin N, ∀ j : ℕ, i.1 < 3 → j < k → ∀ (hm' : i.1 + j * 3 < N),
      unitIntervalGaps y ⟨i.1 + j * 3, hm'⟩ = unitIntervalGaps y i)
    (hnot_all_eq : ¬ (d₀ = d₁ ∧ d₁ = d₂)) (hθ_mem : θ ∈ Finset.univ.image y)
    (himg : ∀ j : Fin N, unitOrbitPt θ N j ∈ Finset.univ.image y)
    (himg_y : ∀ r : Fin N, y r ∈ Finset.univ.image (unitOrbitPt θ N)) :
    False := by
  have hL : (k : ℝ) * L = 1 := hL_def ▸ ssh_k_mul_periodLen_eq_one (by omega) hk1 hNk hy0 hper
  have hLpos : 0 < L := periodLen_pos hk1 hL
  have hL_eq : L = d₀ + d₁ + d₂ := by
    rw [← hL_def, ← hd0_def, ← hd1_def, ← hd2_def, sshPeriodLen, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hd0_pos : 0 < d₀ := hd0_def ▸ hd_pos ⟨0, by nlinarith⟩
  have hd1_pos : 0 < d₁ := hd1_def ▸ hd_pos ⟨1, by nlinarith⟩
  have hd2_pos : 0 < d₂ := hd2_def ▸ hd_pos ⟨2, by nlinarith⟩
  have hrem_of_mul : ∀ (j : ℕ) (hj : j < N) (a : ℕ) (c : ℝ),
      0 ≤ c → c < L → (j : ℝ) * θ = (a : ℝ) * L + c →
      c = 0 ∨ c = d₀ ∨ c = d₀ + d₁ := by
    intro j hj a c hc0 hcL hmul
    have hfr : unitOrbitPt θ N ⟨j, hj⟩ = ((a % k : ℕ) : ℝ) * L + c := by
      rw [unitOrbitPt_def]; dsimp only; rw [hmul]
      exact fract_natCast_mul_add hk1 hL c hc0 hcL a
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg ⟨j, hj⟩)
    have hr_eq := ssh_point_eq_mul_add_prefix (by omega) hk1 hNk hy0 hper (u := r.1) r.isLt
    rw [show (⟨r.1, r.isLt⟩ : Fin N) = r from Fin.ext rfl, hL_def] at hr_eq
    rw [← hr, hr_eq] at hfr
    have hrem_bd : 0 ≤ sshPrefixGap y 3 (by nlinarith) (r.1 % 3) ∧
        sshPrefixGap y 3 (by nlinarith) (r.1 % 3) < L :=
      ⟨sshPrefixGap_nonneg 3 (by nlinarith) hd_pos _,
        hL_def ▸ sshPrefixGap_lt_periodLen 3 (by nlinarith) hd_pos (Nat.mod_lt _ (by omega))⟩
    have hc_eq := (eq_of_natCast_mul_add_eq hLpos ⟨hc0, hcL⟩ hrem_bd hfr.symm).2
    have hmod3 : r.1 % 3 = 0 ∨ r.1 % 3 = 1 ∨ r.1 % 3 = 2 := by omega
    rcases hmod3 with hm0 | hm1 | hm2
    · rw [hm0, sshPrefixGap_zero] at hc_eq; exact Or.inl hc_eq
    · rw [hm1, sshPrefixGap_succ y 3 (by nlinarith) (by omega), sshPrefixGap_zero, zero_add,
        hd0_def] at hc_eq
      exact Or.inr (Or.inl hc_eq)
    · rw [hm2, sshPrefixGap_succ y 3 (by nlinarith) (by omega),
        sshPrefixGap_succ y 3 (by nlinarith) (by omega), sshPrefixGap_zero, zero_add,
        hd0_def, hd1_def] at hc_eq
      exact Or.inr (Or.inr hc_eq)
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hθ_mem
  have hr₀_eq := ssh_point_eq_mul_add_prefix (by omega) hk1 hNk hy0 hper (u := r₀.1) r₀.isLt
  rw [show (⟨r₀.1, r₀.isLt⟩ : Fin N) = r₀ from Fin.ext rfl, hr₀, hL_def] at hr₀_eq
  have hr₀_mod : r₀.1 % 3 = 0 ∨ r₀.1 % 3 = 1 ∨ r₀.1 % 3 = 2 := by omega
  rcases hr₀_mod with hm0 | hm1 | hm2
  · rw [hm0, sshPrefixGap_zero, add_zero] at hr₀_eq
    exact ssh_zero_rem_absurd (by nlinarith) (by omega) hk1 hNk hL_def hd0_def hy0 hd_pos hper
      (himg_y ⟨1, by nlinarith⟩) hr₀_eq
  · rw [hm1, sshPrefixGap_succ y 3 (by nlinarith) (by omega), sshPrefixGap_zero,
      zero_add, hd0_def] at hr₀_eq
    rcases lt_or_ge (2 * d₀) L with h2d_lt | h2d_ge
    · have hrem2 := hrem_of_mul 2 (by nlinarith) (2 * (r₀.1 / 3)) (2 * d₀)
        (by linarith) h2d_lt (by rw [hr₀_eq]; push_cast; ring)
      have hd01 : d₀ = d₁ := by rcases hrem2 with h0 | h1 | h2 <;> linarith
      rcases lt_or_ge d₀ d₂ with hd02_lt | hd02_ge
      · have hrem3 := hrem_of_mul 3 (by nlinarith) (3 * (r₀.1 / 3)) (3 * d₀)
          (by linarith) (by linarith) (by rw [hr₀_eq]; push_cast; ring)
        rcases hrem3 with h0 | h1 | h2 <;> linarith
      · have hrem3 := hrem_of_mul 3 (by nlinarith) (3 * (r₀.1 / 3) + 1) (d₀ - d₂)
          (by linarith) (by linarith) (by rw [hr₀_eq]; push_cast; linarith)
        have hd02 : d₀ = d₂ := by rcases hrem3 with h0 | h1 | h2 <;> linarith
        exact hnot_all_eq ⟨hd01, by linarith⟩
    · have hrem2 := hrem_of_mul 2 (by nlinarith) (2 * (r₀.1 / 3) + 1) (2 * d₀ - L)
        (by linarith) (by linarith) (by rw [hr₀_eq]; push_cast; ring)
      have hhalf : 2 * d₀ = L := by rcases hrem2 with h0 | h1 | h2 <;> linarith
      have hy2 : y ⟨2, by nlinarith⟩ = d₀ + d₁ := by
        have hpt :=
          ssh_point_eq_mul_add_prefix (by omega) hk1 hNk hy0 hper (u := 2) (by nlinarith)
        rw [show (2 / 3 : ℕ) = 0 from by omega, show (2 % 3 : ℕ) = 2 from by omega,
          Nat.cast_zero, zero_mul, zero_add, sshPrefixGap_succ y 3 (by nlinarith) (by omega),
          sshPrefixGap_succ y 3 (by nlinarith) (by omega), sshPrefixGap_zero, zero_add,
          hd0_def, hd1_def] at hpt
        exact hpt
      exact ssh_two_mul_rem_eq_absurd (by omega) hk1 hNk hL_def hy0 hper hr₀_eq hd0_pos.le
        hhalf (by linarith) (by linarith) (by linarith) (by linarith)
        (hy2 ▸ himg_y ⟨2, by nlinarith⟩)
  · rw [hm2, sshPrefixGap_succ y 3 (by nlinarith) (by omega),
      sshPrefixGap_succ y 3 (by nlinarith) (by omega), sshPrefixGap_zero, zero_add,
      hd0_def, hd1_def] at hr₀_eq
    rcases lt_or_ge (2 * (d₀ + d₁)) L with h2d_lt | h2d_ge
    · have hrem2 := hrem_of_mul 2 (by nlinarith) (2 * (r₀.1 / 3)) (2 * (d₀ + d₁))
        (by linarith) h2d_lt (by rw [hr₀_eq]; push_cast; ring)
      rcases hrem2 with h0 | h1 | h2 <;> linarith
    · have hrem2 := hrem_of_mul 2 (by nlinarith) (2 * (r₀.1 / 3) + 1) (2 * (d₀ + d₁) - L)
        (by linarith) (by linarith) (by rw [hr₀_eq]; push_cast; ring)
      rcases hrem2 with h0 | h1 | h2
      · have hy1 : y ⟨1, by nlinarith⟩ = d₀ := by
          have hpt :=
            ssh_point_eq_mul_add_prefix (by omega) hk1 hNk hy0 hper (u := 1) (by nlinarith)
          rw [show (1 / 3 : ℕ) = 0 from by omega, show (1 % 3 : ℕ) = 1 from by omega,
            Nat.cast_zero, zero_mul, zero_add, sshPrefixGap_succ y 3 (by nlinarith) (by omega),
            sshPrefixGap_zero, zero_add, hd0_def] at hpt
          exact hpt
        exact ssh_two_mul_rem_eq_absurd (by omega) hk1 hNk hL_def hy0 hper hr₀_eq
          (by linarith) (by linarith) hd0_pos.le (by linarith) hd0_pos.ne' (by linarith)
          (hy1 ▸ himg_y ⟨1, by nlinarith⟩)
      · have hd12 : d₁ = d₂ := by linarith
        rcases lt_or_ge d₀ d₂ with hd02_lt | hd02_ge
        · have hrem3 := hrem_of_mul 3 (by nlinarith) (3 * (r₀.1 / 3) + 1) (2 * d₀ + d₂)
            (by linarith) (by linarith) (by rw [hr₀_eq]; push_cast; linarith)
          rcases hrem3 with h0 | h1' | h2' <;> linarith
        · have hrem3 := hrem_of_mul 3 (by nlinarith) (3 * (r₀.1 / 3) + 2) (d₀ - d₂)
            (by linarith) (by linarith) (by rw [hr₀_eq]; push_cast; linarith)
          have hd02 : d₀ = d₂ := by rcases hrem3 with h0 | h1' | h2' <;> linarith
          exact hnot_all_eq ⟨by linarith, hd12⟩
      · linarith

/-- Exact characterization of SSH-3 three-gap orbits: `threeGapUnitSorted θ hN hinj` is an
SSH-3 model if and only if `N = 3`, `θ ≠ 1 / 3`, and `θ ≠ 2 / 3`. -/
theorem prop_ssh3_iff {θ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    IsSSHModel 3 (threeGapUnitSorted θ hN hinj) ↔ N = 3 ∧ θ ≠ 1 / 3 ∧ θ ≠ 2 / 3 := by
  have hθ_fract : Int.fract θ = θ := Int.fract_eq_self.mpr ⟨hθ0.le, hθ1⟩
  constructor
  · intro hssh
    rw [isSSHModel_iff] at hssh
    rcases hssh with ⟨_, ⟨k, hk1, hNk, hper⟩, hy_mono, hy_bd, ⟨hm, hy0⟩, ⟨a, b, ha, hb, hab⟩⟩
    have hd_pos : ∀ i : Fin N, 0 < unitIntervalGaps (threeGapUnitSorted θ hN hinj) i :=
      fun i ↦ unitIntervalGaps_pos hy_mono (fun j ↦ (hy_bd j).2) i
    have hnot_all_eq : ¬ (unitIntervalGaps (threeGapUnitSorted θ hN hinj) ⟨0, by nlinarith⟩ =
          unitIntervalGaps (threeGapUnitSorted θ hN hinj) ⟨1, by nlinarith⟩ ∧
        unitIntervalGaps (threeGapUnitSorted θ hN hinj) ⟨1, by nlinarith⟩ =
          unitIntervalGaps (threeGapUnitSorted θ hN hinj) ⟨2, by nlinarith⟩) := by
      rintro ⟨h01, h12⟩
      have hidx : ∀ c : Fin N, c.1 < 3 →
          unitIntervalGaps (threeGapUnitSorted θ hN hinj) c =
            unitIntervalGaps (threeGapUnitSorted θ hN hinj) ⟨0, by nlinarith⟩ := fun c hc ↦ by
        rcases Nat.lt_trichotomy c.1 1 with hc0 | hc1 | hc2
        · exact congrArg _ (Fin.ext (by dsimp; omega))
        · rw [show c = ⟨1, by nlinarith⟩ from Fin.ext hc1, ← h01]
        · rw [show c = ⟨2, by nlinarith⟩ from Fin.ext (by dsimp; omega), ← h12, ← h01]
      exact hab ((hidx a ha).trans (hidx b hb).symm)
    rcases eq_or_lt_of_le hk1 with hk_eq | hk_gt
    · subst hk_eq
      obtain rfl : N = 3 := by omega
      refine ⟨rfl, ?_⟩
      rcases lt_or_gt_of_ne (ssh3_ne_half hinj) with hlt | hgt
      · obtain ⟨hd0, hd1, hd2⟩ := ssh3_gaps_of_lt_half hN hθ0 hlt hinj
        refine ⟨fun h13 ↦ hnot_all_eq ⟨hd0.trans hd1.symm, ?_⟩, fun h23 ↦ by linarith⟩
        rw [show (⟨1, by nlinarith⟩ : Fin 3) = 1 from Fin.ext rfl,
          show (⟨2, by nlinarith⟩ : Fin 3) = 2 from Fin.ext rfl, hd1, hd2, h13]
        norm_num
      · obtain ⟨hd0, hd1, hd2⟩ := ssh3_gaps_of_half_lt hN hgt hθ1 hinj
        refine ⟨fun h13 ↦ by linarith, fun h23 ↦ hnot_all_eq ⟨?_, hd1.trans hd2.symm⟩⟩
        rw [show (⟨0, by nlinarith⟩ : Fin 3) = 0 from Fin.ext rfl,
          show (⟨1, by nlinarith⟩ : Fin 3) = 1 from Fin.ext rfl, hd0, hd1, h23]
        norm_num
    · exfalso
      have hθ_mem : θ ∈ Finset.univ.image (threeGapUnitSorted θ hN hinj) := by
        rw [image_threeGapUnitSorted]
        refine Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [unitOrbitPt_def, hθ_fract]
      exact ssh3_gt_one_core hk1 hNk hk_gt rfl rfl rfl rfl hd_pos hy0 hper hnot_all_eq hθ_mem
        (fun j ↦ unitOrbitPt_mem_image_sorted θ hN hinj j)
        (fun r ↦ threeGapUnitSorted_mem_image θ hN hinj r)
  · rintro ⟨rfl, hne13, hne23⟩
    rw [isSSHModel_iff]
    refine ⟨by omega, ⟨1, le_rfl, by omega, ?_⟩, strictMono_threeGapUnitSorted θ hN hinj,
      fun i ↦ ⟨threeGapUnitSorted_nonneg θ hN hinj i, threeGapUnitSorted_lt_one θ hN hinj i⟩,
      ⟨by omega, threeGapUnitSorted_zero θ hN hinj⟩, ?_⟩
    · intro i j _ hj hm'
      obtain rfl : j = 0 := by omega
      rw [show (⟨i.1 + 0 * 3, hm'⟩ : Fin 3) = i from Fin.ext (by simp)]
    · rcases lt_or_gt_of_ne (ssh3_ne_half hinj) with hlt | hgt
      · obtain ⟨hd0, _, hd2⟩ := ssh3_gaps_of_lt_half hN hθ0 hlt hinj
        exact ⟨0, 2, by decide, by decide, fun heq ↦ hne13 (by rw [hd0, hd2] at heq; linarith)⟩
      · obtain ⟨hd0, hd1, _⟩ := ssh3_gaps_of_half_lt hN hgt hθ1 hinj
        exact ⟨0, 1, by decide, by decide, fun heq ↦ hne23 (by rw [hd0, hd1] at heq; linarith)⟩

end SSH3Proposition

section NonVacuityExamples

/-- Non-vacuity witness: the two-point three-gap orbit at `θ = 1 / 3` is an SSH-2 model. -/
theorem isSSHModel_two_one_third :
    IsSSHModel 2
      (threeGapUnitSorted ((1 : ℕ) / (3 : ℕ) : ℝ) (by omega)
        (injective_unitOrbitPt_of_rat (by norm_num) (by norm_num : Nat.Coprime 1 3)
          (by omega : 2 ≤ 3))) := by
  have hinj :=
    injective_unitOrbitPt_of_rat (by norm_num) (by norm_num : Nat.Coprime 1 3) (by omega : 2 ≤ 3)
  exact (prop_ssh2_iff (by omega) (by norm_num) (by norm_num) hinj).mpr ⟨rfl, by norm_num⟩

/-- Non-vacuity witness: the three-point three-gap orbit at `θ = 1 / 4` is an SSH-3 model. -/
theorem isSSHModel_three_one_fourth :
    IsSSHModel 3
      (threeGapUnitSorted ((1 : ℕ) / (4 : ℕ) : ℝ) (by omega)
        (injective_unitOrbitPt_of_rat (by norm_num) (by norm_num : Nat.Coprime 1 4)
          (by omega : 3 ≤ 4))) := by
  have hinj :=
    injective_unitOrbitPt_of_rat (by norm_num) (by norm_num : Nat.Coprime 1 4) (by omega : 3 ≤ 4)
  exact (prop_ssh3_iff (by omega) (by norm_num) (by norm_num) hinj).mpr
    ⟨rfl, by norm_num, by norm_num⟩

/-- Negative benchmark: the three-point three-gap orbit at `θ = 1 / 3` has equal gaps and is
not an SSH-3 model. -/
theorem not_isSSHModel_three_one_third :
    ¬ IsSSHModel 3
      (threeGapUnitSorted ((1 : ℕ) / (3 : ℕ) : ℝ) (by omega)
        (injective_unitOrbitPt_of_rat (by norm_num) (by norm_num : Nat.Coprime 1 3)
          (by omega : 3 ≤ 3))) := by
  have hinj :=
    injective_unitOrbitPt_of_rat (by norm_num) (by norm_num : Nat.Coprime 1 3) (by omega : 3 ≤ 3)
  rw [prop_ssh3_iff (by omega) (by norm_num) (by norm_num) hinj]
  norm_num

end NonVacuityExamples

end Papers.arxiv_2501_05402
