module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "On Unconditionality and
   Higher-Order Schreier Unconditionality", arXiv:2510.02783, https://arxiv.org/abs/2510.02783.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02783.SchreierTree

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Condition A, Approximating Sequence Selection, and $S_{\omega_1}$

Formalizes Sections 4 and 6 (combinatorial part) of Mark Shiliaev,
*On Unconditionality and Higher-Order Schreier Unconditionality* (`arXiv:2510.02783`):

1. **Approximating sequence perturbations** (Section 4): Lemma 4.1 (`schreierFamily_add_nat_mono`:
   `m ≤ n` and `S_α ⊆ S_β` imply `S_{α + m} ⊆ S_{β + n}`) and Corollary 4.2
   (`ApproxSystemUpTo.shiftAt`, `\label{cor_approx}`: shifting a limit ordinal's approximating
   sequence by a monotone sequence `g : ℕ → ℕ` preserves all approximating-sequence axioms).
2. **Condition A and diagonalizing approximating sequences** (Section 4): `ConditionA`
   (`main.tex:257-261`, `main.tex:382-384`), its characterization
   `conditionA_iff_boundingNumber_eq_aleph_one` ($\mathfrak{b} = \aleph_1$), its deduction from
   the Continuum Hypothesis `conditionA_of_continuumHypothesis`, and Lemma 4.3
   (`exists_approxSystem_treeRank_ge`), showing that under Condition A
   one can choose approximating sequences with $F(n, \alpha) \ge h_\alpha(n)$ so that
   $H_{\omega_1}$ is not uniformly bounded.
3. **Negation of Condition A and $S_{\omega_1}$** (Section 6): finiteness of interval lengths in
   $S_\alpha$ (`exists_Icc_notMem_schreierFamily`), the maximal interval upper bound
   `intervalUpperBound` ($G(n, \alpha)$, Remark 6.1, `main.tex:431-440`), `intervalBoundFamily`
   ($H_{\mathrm{gen}}$, `main.tex:441`), Lemmas 6.2–6.3 (`isUniformlyBounded_intervalBoundFamily`,
   `exists_uncountable_intervalBound_le`), Definition 6.4 (`schreierOmega1` $= S_{\omega_1}$),
   hereditariness (`isHereditaryFamily_schreierOmega1`), and Lemma 6.6
   (`exists_Icc_notMem_schreierOmega1`).

## Main declarations

- `schreierFamily_add_nat_mono`, `ApproxSystemUpTo`, `ApproxSystemUpTo.shiftAt`,
  `defaultApproxSystem`
- `ConditionA`, `conditionA_iff_boundingNumber_eq_aleph_one`,
  `conditionA_of_continuumHypothesis`, `exists_approxSystem_treeRank_ge`,
  `not_isUniformlyBounded_treeRankFamily_of_treeRank_ge`
- `exists_Icc_notMem_schreierFamily`, `intervalUpperBound`, `intervalUpperBound_spec`,
  `monotone_intervalUpperBound`, `intervalBoundFamily`, `isUniformlyBounded_intervalBoundFamily`,
  `exists_uncountable_intervalBound_le`, `schreierOmega1`, `isHereditaryFamily_schreierOmega1`,
  `exists_Icc_notMem_schreierOmega1`

## Source correspondence

- `main.tex:257-261`, `main.tex:382-384`: `ConditionA`, `conditionA_of_continuumHypothesis`
- `main.tex:371-380`: `schreierFamily_add_nat_mono`,
  `ApproxSystemUpTo.shiftAt`
- `main.tex:391-404`: `defaultApproxSystem`,
  `exists_approxSystem_treeRank_ge`, `not_isUniformlyBounded_treeRankFamily_of_treeRank_ge`
- `main.tex:431-486`: `intervalUpperBound`, `intervalBoundFamily`,
  `isUniformlyBounded_intervalBoundFamily`, `exists_uncountable_intervalBound_le`,
  `schreierOmega1`, `isHereditaryFamily_schreierOmega1`, `exists_Icc_notMem_schreierOmega1`

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set
open scoped Cardinal Ordinal Topology

namespace Papers.arxiv_2510_02783

/-! ### Section 4: Lemma 4.1, Corollary 4.2, Condition A, and Lemma 4.3 -/

private noncomputable def treeRankRaw (approx : Ordinal.{0} → ℕ → Ordinal.{0})
    (hlt : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx β n < β)
    (n : ℕ) (α : Ordinal.{0}) : ℕ :=
  Ordinal.limitRecOn α
    0
    (fun _ ih ↦ ih + 1)
    (fun β hβ ih ↦ (Finset.Iic n).sup fun m ↦ ih (approx β m) (hlt β hβ m))

private theorem treeRankRaw_eq_treeRank (sys : ApproxSystem) (n : ℕ) (α : Ordinal.{0}) :
    treeRankRaw sys.approx sys.approx_lt n α = treeRank sys n α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [treeRankRaw, Ordinal.limitRecOn_zero, treeRank_zero]
  | add_one γ ih =>
    rw [treeRankRaw, Ordinal.limitRecOn_add_one, treeRank_add_one]
    exact congrArg (· + 1) ih
  | limit β hβ ih =>
    rw [treeRankRaw, Ordinal.limitRecOn_limit _ _ _ _ hβ, treeRank_limit sys n hβ]
    exact Finset.sup_congr rfl fun m _ ↦ ih (sys.approx β m) (sys.approx_lt β hβ m)

private theorem schreierFamilyRaw_eq_of_eq_on_le {approx₁ approx₂ : Ordinal.{0} → ℕ → Ordinal.{0}}
    (_hlt₁ : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx₁ β n < β)
    (hlt₂ : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx₂ β n < β)
    (γ : Ordinal.{0})
    (heq : ∀ μ ≤ γ, Order.IsSuccLimit μ → approx₁ μ = approx₂ μ) :
    SchreierFamilyRaw approx₁ γ = SchreierFamilyRaw approx₂ γ := by
  induction γ using Ordinal.limitRecOn with
  | zero => rw [schreierFamilyRaw_zero, schreierFamilyRaw_zero]
  | add_one δ ih =>
    rw [schreierFamilyRaw_add_one, schreierFamilyRaw_add_one]
    congr 1
    exact ih fun μ hμ hlim ↦ heq μ (hμ.trans (Order.le_succ δ)) hlim
  | limit β hβ ih =>
    rw [schreierFamilyRaw_limit approx₁ hβ, schreierFamilyRaw_limit approx₂ hβ]
    have hβeq : approx₁ β = approx₂ β := heq β le_rfl hβ
    ext E
    simp only [Set.mem_ofPred_eq, hβeq]
    constructor
    · rintro ⟨m, hm, _, hE⟩
      refine ⟨m, hm, hlt₂ β hβ m, ?_⟩
      have hsub : approx₂ β m ≤ β := (hlt₂ β hβ m).le
      rwa [← ih (approx₂ β m) (hlt₂ β hβ m) fun μ hμ hlim ↦ heq μ (hμ.trans hsub) hlim]
    · rintro ⟨m, hm, _, hE⟩
      refine ⟨m, hm, hβeq ▸ hlt₂ β hβ m, ?_⟩
      have hsub : approx₂ β m ≤ β := (hlt₂ β hβ m).le
      rwa [ih (approx₂ β m) (hlt₂ β hβ m) fun μ hμ hlim ↦ heq μ (hμ.trans hsub) hlim]

private theorem treeRankRaw_eq_of_eq_on_le {approx₁ approx₂ : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hlt₁ : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx₁ β n < β)
    (hlt₂ : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx₂ β n < β)
    (n : ℕ) (γ : Ordinal.{0})
    (heq : ∀ μ ≤ γ, Order.IsSuccLimit μ → approx₁ μ = approx₂ μ) :
    treeRankRaw approx₁ hlt₁ n γ = treeRankRaw approx₂ hlt₂ n γ := by
  induction γ using Ordinal.limitRecOn with
  | zero => simp [treeRankRaw]
  | add_one δ ih =>
    rw [treeRankRaw, Ordinal.limitRecOn_add_one, treeRankRaw, Ordinal.limitRecOn_add_one]
    exact congrArg (· + 1) (ih fun μ hμ hlim ↦ heq μ (hμ.trans (Order.le_succ δ)) hlim)
  | limit β hβ ih =>
    rw [treeRankRaw, Ordinal.limitRecOn_limit _ _ _ _ hβ,
      treeRankRaw, Ordinal.limitRecOn_limit _ _ _ _ hβ]
    have hβeq : approx₁ β = approx₂ β := heq β le_rfl hβ
    refine Finset.sup_congr rfl fun m _ ↦ ?_
    simp only [hβeq]
    have hlt := hlt₂ β hβ m
    exact ih (approx₂ β m) hlt fun μ hμ hlim ↦ heq μ (hμ.trans hlt.le) hlim

/-- Lemma 4.1 (`main.tex:371-376`): if `m ≤ n` and `S_α ⊆ S_β`, then `S_{α + m} ⊆ S_{β + n}`. -/
theorem schreierFamily_add_nat_mono (sys : ApproxSystem) {α β : Ordinal.{0}} {m n : ℕ}
    (hmn : m ≤ n) (hsub : SchreierFamily sys α ⊆ SchreierFamily sys β) :
    SchreierFamily sys (α + (m : Ordinal.{0})) ⊆ SchreierFamily sys (β + (n : Ordinal.{0})) := by
  have hstep : ∀ k : ℕ,
      SchreierFamily sys (α + (k : Ordinal.{0})) ⊆ SchreierFamily sys (β + (k : Ordinal.{0})) := by
    intro k
    induction k with
    | zero => simpa using hsub
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← add_assoc,
        schreierFamily_add_one, schreierFamily_add_one]
      exact schreierStep_mono ih
  have hmono_right : ∀ d : ℕ,
      SchreierFamily sys (β + (m : Ordinal.{0})) ⊆
        SchreierFamily sys (β + ((m + d : ℕ) : Ordinal.{0})) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Nat.cast_succ, ← add_assoc, schreierFamily_add_one]
      exact ih.trans (fun _ h ↦ mem_schreierStep_of_mem h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact (hstep m).trans (hmono_right d)

private theorem schreierFamilyRaw_add_nat_mono {approx : Ordinal.{0} → ℕ → Ordinal.{0}}
    {α β : Ordinal.{0}} {m n : ℕ} (hmn : m ≤ n)
    (hsub : SchreierFamilyRaw approx α ⊆ SchreierFamilyRaw approx β) :
    SchreierFamilyRaw approx (α + (m : Ordinal.{0})) ⊆
      SchreierFamilyRaw approx (β + (n : Ordinal.{0})) := by
  have hstep : ∀ k : ℕ,
      SchreierFamilyRaw approx (α + (k : Ordinal.{0})) ⊆
        SchreierFamilyRaw approx (β + (k : Ordinal.{0})) := by
    intro k
    induction k with
    | zero => simpa using hsub
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← add_assoc,
        schreierFamilyRaw_add_one, schreierFamilyRaw_add_one]
      exact schreierStep_mono ih
  have hmono_right : ∀ d : ℕ,
      SchreierFamilyRaw approx (β + (m : Ordinal.{0})) ⊆
        SchreierFamilyRaw approx (β + ((m + d : ℕ) : Ordinal.{0})) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Nat.cast_succ, ← add_assoc, schreierFamilyRaw_add_one]
      exact ih.trans (fun _ h ↦ mem_schreierStep_of_mem h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact (hstep m).trans (hmono_right d)

private lemma add_nat_lt_add_nat_of_lt {a b : Ordinal.{0}} (hab : a < b) (k : ℕ) :
    a + (k : Ordinal.{0}) < b + (k : Ordinal.{0}) := by
  induction k with
  | zero => simpa using hab
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← add_assoc,
      ← Order.succ_eq_add_one, ← Order.succ_eq_add_one]
    exact Order.succ_lt_succ ih

private lemma isSuccLimit_add_nat_lt {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β)
    {α : Ordinal.{0}} (hα : α < β) (k : ℕ) :
    α + (k : Ordinal.{0}) < β := by
  induction k with
  | zero => simpa using hα
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← Order.succ_eq_add_one]
    exact hβ.succ_lt ih

/-- Prefix of an approximating system valid up to a bound `bound : Ordinal.{0}`. -/
structure ApproxSystemUpTo (bound : Ordinal.{0}) where
  /-- Assignment of approximating sequences `ℕ → Ordinal.{0}` at limit ordinals. -/
  approx : Ordinal.{0} → ℕ → Ordinal.{0}
  /-- Every term `approx β n` at any limit ordinal `β` lies strictly below `β`. -/
  approx_lt : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx β n < β
  /-- Every term `approx β n` for a countable limit ordinal `β ≤ bound` is a successor ordinal. -/
  isSucc : ∀ β ≤ bound, β < ω₁ → Order.IsSuccLimit β → ∀ n : ℕ, ∃ γ : Ordinal.{0},
    approx β n = Order.succ γ
  /-- `approx β` is strictly increasing for every countable limit ordinal `β ≤ bound`. -/
  strictMono : ∀ β ≤ bound, β < ω₁ → Order.IsSuccLimit β → StrictMono (approx β)
  /-- `⨆ n, approx β n = β` for every countable limit ordinal `β ≤ bound`. -/
  iSup_eq : ∀ β ≤ bound, β < ω₁ → Order.IsSuccLimit β → ⨆ n : ℕ, approx β n = β
  /-- Monotonicity `S_{approx β n} ⊆ S_{approx β (n + 1)}` for limit ordinals `β ≤ bound`. -/
  schreier_mono : ∀ β ≤ bound, β < ω₁ → Order.IsSuccLimit β → ∀ n : ℕ,
    SchreierFamilyRaw approx (approx β n) ⊆ SchreierFamilyRaw approx (approx β (n + 1))

/-- Restricts a full `ApproxSystem` to `ApproxSystemUpTo bound`. -/
def ApproxSystem.toUpTo (sys : ApproxSystem) (bound : Ordinal.{0}) : ApproxSystemUpTo bound where
  approx := sys.approx
  approx_lt := sys.approx_lt
  isSucc β _ hβ₁ hβ n := sys.isSucc β hβ₁ hβ n
  strictMono β _ hβ₁ hβ := sys.strictMono β hβ₁ hβ
  iSup_eq β _ hβ₁ hβ := sys.iSup_eq β hβ₁ hβ
  schreier_mono β _ hβ₁ hβ n := sys.schreier_mono β hβ₁ hβ n

/-- Promotes `ApproxSystemUpTo ω₁` to a full `ApproxSystem`. -/
def ApproxSystemUpTo.toApproxSystem (sys : ApproxSystemUpTo ω₁) : ApproxSystem where
  approx := sys.approx
  approx_lt := sys.approx_lt
  isSucc β hβ₁ hβ n := sys.isSucc β hβ₁.le hβ₁ hβ n
  strictMono β hβ₁ hβ := sys.strictMono β hβ₁.le hβ₁ hβ
  iSup_eq β hβ₁ hβ := sys.iSup_eq β hβ₁.le hβ₁ hβ
  schreier_mono β hβ₁ hβ n := sys.schreier_mono β hβ₁.le hβ₁ hβ n

/-- Corollary 4.2 (`\label{cor_approx}`, `main.tex:377-380`): modifying a limit ordinal `β₀`'s
approximating sequence `(β_n)` to `(β_n + g(n))` for a monotone sequence `g : ℕ → ℕ` yields
another valid approximating system up to `β₀`. -/
noncomputable def ApproxSystemUpTo.shiftAt {bound : Ordinal.{0}} (sys : ApproxSystemUpTo bound)
    (β₀ : Ordinal.{0}) (hβ₀_le : β₀ ≤ bound) (hβ₀ : Order.IsSuccLimit β₀)
    (g : ℕ → ℕ) (hg : Monotone g) : ApproxSystemUpTo β₀ where
  approx μ n := if μ = β₀ then sys.approx β₀ n + (g n : Ordinal.{0}) else sys.approx μ n
  approx_lt μ hμ n := by
    by_cases h : μ = β₀
    · subst h; simp only [↓reduceIte]
      exact isSuccLimit_add_nat_lt hβ₀ (sys.approx_lt μ hβ₀ n) (g n)
    · simp only [h, ↓reduceIte]; exact sys.approx_lt μ hμ n
  isSucc μ hμ_le hμ₁ hμ n := by
    by_cases h : μ = β₀
    · subst h; simp only [↓reduceIte]
      obtain ⟨γ, hγ⟩ := sys.isSucc μ hβ₀_le hμ₁ hβ₀ n
      refine ⟨γ + (g n : Ordinal.{0}), ?_⟩
      rw [hγ, Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc, add_assoc,
        ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.add_comm 1 (g n)]
    · simp only [h, ↓reduceIte]; exact sys.isSucc μ (hμ_le.trans hβ₀_le) hμ₁ hμ n
  strictMono μ hμ_le hμ₁ hμ a b hab := by
    by_cases h : μ = β₀
    · subst h; simp only [↓reduceIte]
      exact (add_nat_lt_add_nat_of_lt (sys.strictMono μ hβ₀_le hμ₁ hβ₀ hab) (g a)).trans_le
        (add_le_add_right (Nat.cast_le.mpr (hg hab.le)) _)
    · simp only [h, ↓reduceIte]; exact sys.strictMono μ (hμ_le.trans hβ₀_le) hμ₁ hμ hab
  iSup_eq μ hμ_le hμ₁ hμ := by
    by_cases h : μ = β₀
    · subst h; simp only [↓reduceIte]
      refine le_antisymm ?_ ?_
      · refine Ordinal.iSup_le fun n ↦
          (isSuccLimit_add_nat_lt hβ₀ (sys.approx_lt μ hβ₀ n) (g n)).le
      · conv_lhs => rw [← sys.iSup_eq μ hβ₀_le hμ₁ hβ₀]
        refine Ordinal.iSup_le fun n ↦ ?_
        exact (le_self_add (a := sys.approx μ n) (b := (g n : Ordinal.{0}))).trans
          (Ordinal.le_iSup (fun m ↦ sys.approx μ m + (g m : Ordinal.{0})) n)
    · simp only [h, ↓reduceIte]; exact sys.iSup_eq μ (hμ_le.trans hβ₀_le) hμ₁ hμ
  schreier_mono μ hμ_le hμ₁ hμ n := by
    have hlt_all : ∀ ν : Ordinal.{0}, Order.IsSuccLimit ν → ∀ k : ℕ,
        (if ν = β₀ then sys.approx β₀ k + (g k : Ordinal.{0}) else sys.approx ν k) < ν := by
      intro ν hν k
      by_cases h : ν = β₀
      · subst h; simp only [↓reduceIte]
        exact isSuccLimit_add_nat_lt hβ₀ (sys.approx_lt ν hβ₀ k) (g k)
      · simp only [h, ↓reduceIte]; exact sys.approx_lt ν hν k
    by_cases h : μ = β₀
    · subst h; simp only [↓reduceIte]
      have hlt1 : sys.approx μ n + (g n : Ordinal.{0}) < μ :=
        isSuccLimit_add_nat_lt hβ₀ (sys.approx_lt μ hβ₀ n) (g n)
      have hlt2 : sys.approx μ (n + 1) + (g (n + 1) : Ordinal.{0}) < μ :=
        isSuccLimit_add_nat_lt hβ₀ (sys.approx_lt μ hβ₀ (n + 1)) (g (n + 1))
      have heq1 : SchreierFamilyRaw
          (fun ν k ↦ if ν = μ then sys.approx μ k + (g k : Ordinal.{0}) else sys.approx ν k)
          (sys.approx μ n + (g n : Ordinal.{0})) =
          SchreierFamilyRaw sys.approx (sys.approx μ n + (g n : Ordinal.{0})) :=
        schreierFamilyRaw_eq_of_eq_on_le hlt_all sys.approx_lt _ fun ν hν _ ↦ by
          simp [ne_of_lt (hν.trans_lt hlt1)]
      have heq2 : SchreierFamilyRaw
          (fun ν k ↦ if ν = μ then sys.approx μ k + (g k : Ordinal.{0}) else sys.approx ν k)
          (sys.approx μ (n + 1) + (g (n + 1) : Ordinal.{0})) =
          SchreierFamilyRaw sys.approx (sys.approx μ (n + 1) + (g (n + 1) : Ordinal.{0})) :=
        schreierFamilyRaw_eq_of_eq_on_le hlt_all sys.approx_lt _ fun ν hν _ ↦ by
          simp [ne_of_lt (hν.trans_lt hlt2)]
      rw [heq1, heq2]
      exact schreierFamilyRaw_add_nat_mono (hg (Nat.le_succ n))
        (sys.schreier_mono μ hβ₀_le hμ₁ hβ₀ n)
    · simp only [h, ↓reduceIte]
      have hμ_lt : μ < β₀ := lt_of_le_of_ne hμ_le h
      have hlt1 : sys.approx μ n < β₀ := (sys.approx_lt μ hμ n).trans hμ_lt
      have hlt2 : sys.approx μ (n + 1) < β₀ := (sys.approx_lt μ hμ (n + 1)).trans hμ_lt
      have heq1 : SchreierFamilyRaw
          (fun ν k ↦ if ν = β₀ then sys.approx β₀ k + (g k : Ordinal.{0}) else sys.approx ν k)
          (sys.approx μ n) = SchreierFamilyRaw sys.approx (sys.approx μ n) :=
        schreierFamilyRaw_eq_of_eq_on_le hlt_all sys.approx_lt _ fun ν hν _ ↦ by
          simp [ne_of_lt (hν.trans_lt hlt1)]
      have heq2 : SchreierFamilyRaw
          (fun ν k ↦ if ν = β₀ then sys.approx β₀ k + (g k : Ordinal.{0}) else sys.approx ν k)
          (sys.approx μ (n + 1)) = SchreierFamilyRaw sys.approx (sys.approx μ (n + 1)) :=
        schreierFamilyRaw_eq_of_eq_on_le hlt_all sys.approx_lt _ fun ν hν _ ↦ by
          simp [ne_of_lt (hν.trans_lt hlt2)]
      rw [heq1, heq2]
      exact sys.schreier_mono μ (hμ_lt.le.trans hβ₀_le) hμ₁ hμ n

private theorem isHereditaryFamily_schreierFamilyRaw (approx : Ordinal.{0} → ℕ → Ordinal.{0})
    (hlt : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx β n < β)
    (α : Ordinal.{0}) :
    IsHereditaryFamily (SchreierFamilyRaw approx α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [schreierFamilyRaw_zero]; exact isHereditaryFamily_schreierZero
  | add_one γ ih => rw [schreierFamilyRaw_add_one]; exact isHereditaryFamily_schreierStep ih
  | limit β hβ ih =>
    rw [isHereditaryFamily_iff]
    intro A B hB hAB
    rw [schreierFamilyRaw_limit approx hβ] at hB ⊢
    obtain ⟨m, hm, hltm, hBm⟩ := hB
    exact ⟨m, fun x hx ↦ hm x (hAB hx), hltm, isHereditaryFamily_iff.mp (ih _ (hlt β hβ m)) hBm hAB⟩

private theorem empty_mem_schreierFamilyRaw (approx : Ordinal.{0} → ℕ → Ordinal.{0})
    (hlt : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx β n < β)
    (α : Ordinal.{0}) :
    (∅ : Finset ℕ) ∈ SchreierFamilyRaw approx α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [schreierFamilyRaw_zero]; exact empty_mem_schreierZero
  | add_one γ _ => rw [schreierFamilyRaw_add_one]; exact empty_mem_schreierStep _
  | limit β hβ ih =>
    rw [schreierFamilyRaw_limit approx hβ]
    exact ⟨0, by simp, hlt β hβ 0, ih _ (hlt β hβ 0)⟩

private theorem singleton_mem_schreierFamilyRaw (approx : Ordinal.{0} → ℕ → Ordinal.{0})
    (hlt : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx β n < β)
    (x : ℕ) (α : Ordinal.{0}) :
    ({x} : Finset ℕ) ∈ SchreierFamilyRaw approx α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [schreierFamilyRaw_zero]; exact singleton_mem_schreierZero x
  | add_one γ ih => rw [schreierFamilyRaw_add_one]; exact mem_schreierStep_of_mem ih
  | limit β hβ ih =>
    rw [schreierFamilyRaw_limit approx hβ]
    exact ⟨0, by simp, hlt β hβ 0, ih _ (hlt β hβ 0)⟩

private theorem mem_schreierFamilyRaw_zero_subset (approx : Ordinal.{0} → ℕ → Ordinal.{0})
    (hlt : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx β n < β)
    (α : Ordinal.{0}) :
    ∀ E ∈ SchreierFamilyRaw approx α, 0 ∈ E → E ⊆ {0} := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro E hE h0
    rw [schreierFamilyRaw_zero, mem_schreierZero_iff] at hE
    intro x hx
    rw [Finset.mem_singleton]
    by_contra hne
    have h2 : ({0, x} : Finset ℕ).card ≤ E.card :=
      Finset.card_le_card (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hx))
    rw [Finset.card_pair (Ne.symm hne)] at h2
    omega
  | add_one γ ih =>
    intro E hE h0
    rw [schreierFamilyRaw_add_one, mem_schreierStep_iff] at hE
    obtain ⟨m, B, hB, hmin, _, rfl⟩ := hE
    obtain ⟨i₀, _, h0i⟩ := Finset.mem_biUnion.mp h0
    have hm1 : m ≤ 1 := hmin i₀ 0 h0i
    have hm0 : m = 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact Fin.elim0 i₀
      · omega
    subst hm0
    have hBi : B i₀ ⊆ {0} := ih (B i₀) (hB i₀) h0i
    intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    have hj : j = i₀ := Subsingleton.elim j i₀
    exact hBi (hj ▸ hxj)
  | limit β hβ ih =>
    intro E hE h0
    rw [schreierFamilyRaw_limit approx hβ] at hE
    obtain ⟨m, hm, _, hEm⟩ := hE
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero (hm 0 h0)
    subst hm0
    exact ih _ (hlt β hβ 0) E hEm h0

private theorem isAlmostSubset_schreierFamilyRaw_lt
    (approx : Ordinal.{0} → ℕ → Ordinal.{0})
    (hlt : ∀ μ : Ordinal.{0}, Order.IsSuccLimit μ → ∀ n : ℕ, approx μ n < μ)
    (β : Ordinal.{0}) (_hβ₁ : β < ω₁)
    (hiSup : ∀ μ < β, Order.IsSuccLimit μ → ⨆ n : ℕ, approx μ n = μ) :
    ∀ γ < β, ∀ α < γ, IsAlmostSubset (SchreierFamilyRaw approx α) (SchreierFamilyRaw approx γ) := by
  intro γ
  simp only [isAlmostSubset_iff]
  induction γ using Ordinal.limitRecOn with
  | zero => intro _ α hα; exact absurd hα not_lt_bot
  | add_one δ ih =>
    intro hγ_lt α hα
    have hδ_lt : δ < β := (Order.lt_succ δ).trans hγ_lt
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hα
    rcases lt_or_eq_of_le hα with hlt_α | rfl
    · obtain ⟨N, hN⟩ := ih hδ_lt α hlt_α
      refine ⟨N, fun E hE hmin ↦ ?_⟩
      rw [schreierFamilyRaw_add_one]
      exact mem_schreierStep_of_mem (hN E hE hmin)
    · refine ⟨0, fun E hE _ ↦ ?_⟩
      rw [schreierFamilyRaw_add_one]
      exact mem_schreierStep_of_mem hE
  | limit μ hμ ih =>
    intro hμ_lt α hα
    have hlt_sup : α < ⨆ n : ℕ, approx μ n := (hiSup μ hμ_lt hμ).symm ▸ hα
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hlt_sup
    have hk_lt : approx μ k < μ := hlt μ hμ k
    obtain ⟨N₀, hN₀⟩ := ih (approx μ k) hk_lt (hk_lt.trans hμ_lt) α hk
    refine ⟨max N₀ k, fun E hE hmin ↦ ?_⟩
    rw [schreierFamilyRaw_limit approx hμ]
    refine ⟨k, fun x hx ↦ (le_max_right N₀ k).trans (hmin x hx), hk_lt, ?_⟩
    exact hN₀ E hE fun x hx ↦ (le_max_left N₀ k).trans (hmin x hx)

private lemma insert_mem_schreierStep {ℱ : Set (Finset ℕ)}
    (h₀ : ∀ y : ℕ, ({y} : Finset ℕ) ∈ ℱ) {x : ℕ} (hx : 1 ≤ x)
    {F : Finset ℕ} (hF : F ∈ ℱ) (hlt : ∀ y ∈ F, x < y) :
    insert x F ∈ SchreierStep ℱ := by
  rw [mem_schreierStep_iff]
  let B : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then {x} else F
  refine ⟨2, B, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [B, h₀, hF]
  · intro i z hz
    fin_cases i
    · dsimp [B] at hz; rw [Finset.mem_singleton] at hz; omega
    · dsimp [B] at hz; have := hlt z hz; omega
  · intro i j hij
    rw [GreedyBasis.finsetLt_iff]
    intro a ha b hb
    fin_cases i <;> fin_cases j <;> simp at hij
    dsimp [B] at ha hb
    rw [Finset.mem_singleton] at ha
    subst ha
    exact hlt b hb
  · ext z
    simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Finset.mem_singleton, Finset.mem_insert]

private lemma mem_schreierFamilyRaw_add_card_of_one_le
    (approx : Ordinal.{0} → ℕ → Ordinal.{0})
    (hlt : ∀ μ : Ordinal.{0}, Order.IsSuccLimit μ → ∀ n : ℕ, approx μ n < μ) :
    ∀ (r : ℕ) (γ : Ordinal.{0}) (L F : Finset ℕ), L.card = r →
      F ∈ SchreierFamilyRaw approx γ →
      (∀ x ∈ L, 1 ≤ x) →
      (∀ x ∈ L, ∀ y ∈ F, x < y) →
      L ∪ F ∈ SchreierFamilyRaw approx (γ + (r : Ordinal.{0})) := by
  intro r
  induction r with
  | zero =>
    intro γ L F hcard hF _ _
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    simpa using hF
  | succ r ih =>
    intro γ L F hcard hF hL_pos hLF
    have hL_ne : L.Nonempty := Finset.card_pos.mp (by omega)
    let x := L.max' hL_ne
    let L' := L.erase x
    have hx_mem : x ∈ L := Finset.max'_mem L hL_ne
    have hL'_card : L'.card = r := by
      rw [Finset.card_erase_of_mem hx_mem, hcard]
      simp
    have hF' : insert x F ∈ SchreierFamilyRaw approx (γ + 1) := by
      rw [schreierFamilyRaw_add_one]
      exact insert_mem_schreierStep (fun y ↦ singleton_mem_schreierFamilyRaw approx hlt y γ)
        (hL_pos x hx_mem) hF (hLF x hx_mem)
    have hL'_pos : ∀ z ∈ L', 1 ≤ z := fun z hz ↦ hL_pos z (Finset.mem_of_mem_erase hz)
    have hL'F' : ∀ z ∈ L', ∀ y ∈ insert x F, z < y := by
      intro z hz y hy
      rcases Finset.mem_insert.mp hy with rfl | hyF
      · exact Finset.lt_max'_of_mem_erase_max' L hL_ne hz
      · exact hLF z (Finset.mem_of_mem_erase hz) y hyF
    have hunion : L ∪ F = L' ∪ insert x F := by
      ext z
      simp only [L', Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      by_cases hzx : z = x
      · subst hzx; simp [hx_mem]
      · simp [hzx]
    rw [hunion, Nat.add_comm r 1, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact ih (γ + 1) L' (insert x F) hL'_card hF' hL'_pos hL'F'

private theorem schreierFamilyRaw_subset_add_of_isAlmostSubset
    (approx : Ordinal.{0} → ℕ → Ordinal.{0})
    (hlt : ∀ μ : Ordinal.{0}, Order.IsSuccLimit μ → ∀ n : ℕ, approx μ n < μ)
    {α γ : Ordinal.{0}} {N : ℕ}
    (hN : ∀ E ∈ SchreierFamilyRaw approx α, (∀ x ∈ E, N ≤ x) → E ∈ SchreierFamilyRaw approx γ) :
    SchreierFamilyRaw approx α ⊆ SchreierFamilyRaw approx (γ + (N : Ordinal.{0})) := by
  intro E hE
  by_cases h0 : 0 ∈ E
  · have hsub0 := mem_schreierFamilyRaw_zero_subset approx hlt α E hE h0
    have hE0 : E = {0} := Finset.Subset.antisymm hsub0 (Finset.singleton_subset_iff.mpr h0)
    rw [hE0]
    exact singleton_mem_schreierFamilyRaw approx hlt 0 _
  · let L := E.filter (· < N)
    let F := E.filter (N ≤ ·)
    have hF_sub : F ⊆ E := Finset.filter_subset _ E
    have hF_mem : F ∈ SchreierFamilyRaw approx γ := by
      have hFα : F ∈ SchreierFamilyRaw approx α :=
        isHereditaryFamily_iff.mp (isHereditaryFamily_schreierFamilyRaw approx hlt α) hE hF_sub
      exact hN F hFα fun x hx ↦ (Finset.mem_filter.mp hx).2
    have hL_pos : ∀ x ∈ L, 1 ≤ x := by
      intro x hx
      have hxE : x ∈ E := (Finset.mem_filter.mp hx).1
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hxE)
      omega
    have hLF : ∀ x ∈ L, ∀ y ∈ F, x < y := by
      intro x hx y hy
      have hxN : x < N := (Finset.mem_filter.mp hx).2
      have hyN : N ≤ y := (Finset.mem_filter.mp hy).2
      omega
    have hunion : L ∪ F = E := by
      ext x
      simp only [L, F, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hltN : x < N
        · exact Or.inl ⟨hx, hltN⟩
        · exact Or.inr ⟨hx, Nat.le_of_not_lt hltN⟩
    have hL_card : L.card ≤ N := by
      have hsubN : L ⊆ Finset.range N := fun x hx ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      simpa using Finset.card_le_card hsubN
    rw [← hunion]
    exact schreierFamilyRaw_add_nat_mono hL_card subset_rfl
      (mem_schreierFamilyRaw_add_card_of_one_le approx hlt L.card γ L F rfl hF_mem hL_pos hLF)

/-- Alspach–Argyros countable limit extension (`main.tex:399-400`), proved under standard Lean
axioms: given any valid prefix `prev` below a countable limit ordinal `β < ω₁`, there exists a
`β`-approximating sequence `s : ℕ → Ordinal.{0}` of successor ordinals converging strictly
monotonically to `β` with `S_{s n} ⊆ S_{s (n + 1)}`. -/
private theorem exists_approxSeq_of_prev
    (prev : Ordinal.{0} → ℕ → Ordinal.{0})
    (hprev_lt : ∀ μ : Ordinal.{0}, Order.IsSuccLimit μ → ∀ n : ℕ, prev μ n < μ)
    {β : Ordinal.{0}} (hβ₁ : β < ω₁) (hβ : Order.IsSuccLimit β)
    (hprev_iSup : ∀ μ < β, Order.IsSuccLimit μ → ⨆ n : ℕ, prev μ n = μ) :
    ∃ s : ℕ → Ordinal.{0},
      (∀ n : ℕ, ∃ γ : Ordinal.{0}, s n = Order.succ γ) ∧
      StrictMono s ∧
      ⨆ n : ℕ, s n = β ∧
      ∀ n : ℕ, SchreierFamilyRaw prev (s n) ⊆ SchreierFamilyRaw prev (s (n + 1)) := by
  classical
  have hcof : β.cof.ord = ω :=
    (congrArg Cardinal.ord (Ordinal.cof_eq_aleph0_of_isSuccLimit hβ hβ₁)).trans Cardinal.ord_aleph0
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq hcof
  let g : ℕ → Ordinal.{0} := fun n ↦ (f ⟨(n : Ordinal.{0}), Ordinal.natCast_lt_omega0 n⟩).1
  have hg_lt : ∀ n : ℕ, g n < β := fun n ↦
    (f ⟨(n : Ordinal.{0}), Ordinal.natCast_lt_omega0 n⟩).2
  have hg_strict : StrictMono g := fun a b hab ↦
    hf.strictMono (Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr hab))
  have hg_sup : ⨆ n : ℕ, g n = β := by
    refine le_antisymm (Ordinal.iSup_le fun n ↦ (hg_lt n).le) ?_
    rw [← hf.iSup_eq (by simp : (1 : Ordinal.{0}) < ω)]
    refine Ordinal.iSup_le fun i ↦ ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp i.2
    have hi : i = ⟨(n : Ordinal.{0}), Ordinal.natCast_lt_omega0 n⟩ := Subtype.ext hn
    rw [hi]
    exact Ordinal.le_iSup g n
  let State : ℕ → Type 1 := fun n ↦
    {x : Ordinal.{0} // x < β ∧ (∃ γ : Ordinal.{0}, x = Order.succ γ) ∧ g n < x}
  let step : ∀ n : ℕ, State n → State (n + 1) := fun n st ↦
    let hex : ∃ k₀ : ℕ, st.1 < g k₀ := Ordinal.lt_iSup_iff.mp (hg_sup.symm ▸ st.2.1)
    let k := max (Classical.choose hex) (n + 1)
    have hxk : st.1 < g k :=
      (Classical.choose_spec hex).trans_le (hg_strict.monotone (le_max_left _ _))
    have hgn1 : g (n + 1) ≤ g k := hg_strict.monotone (le_max_right _ _)
    have halm := isAlmostSubset_iff.mp
      (isAlmostSubset_schreierFamilyRaw_lt prev hprev_lt β hβ₁ hprev_iSup (g k) (hg_lt k) st.1 hxk)
    let N := Classical.choose halm
    ⟨Order.succ (g k + (N : Ordinal.{0})),
      hβ.succ_lt (isSuccLimit_add_nat_lt hβ (hg_lt k) N),
      ⟨g k + (N : Ordinal.{0}), rfl⟩,
      hgn1.trans_lt ((le_self_add (a := g k) (b := (N : Ordinal.{0}))).trans_lt (Order.lt_succ _))⟩
  have hstep_prop : ∀ (n : ℕ) (st : State n),
      st.1 < (step n st).1 ∧
      SchreierFamilyRaw prev st.1 ⊆ SchreierFamilyRaw prev (step n st).1 := by
    intro n st
    dsimp only [step]
    set hex : ∃ k₀ : ℕ, st.1 < g k₀ := Ordinal.lt_iSup_iff.mp (hg_sup.symm ▸ st.2.1)
    set k := max (Classical.choose hex) (n + 1)
    have hxk : st.1 < g k :=
      (Classical.choose_spec hex).trans_le (hg_strict.monotone (le_max_left _ _))
    set halm := isAlmostSubset_iff.mp
      (isAlmostSubset_schreierFamilyRaw_lt prev hprev_lt β hβ₁ hprev_iSup (g k) (hg_lt k) st.1 hxk)
    set N := Classical.choose halm
    refine ⟨?_, ?_⟩
    · exact hxk.trans ((le_self_add (a := g k) (b := (N : Ordinal.{0}))).trans_lt (Order.lt_succ _))
    · rw [Order.succ_eq_add_one, schreierFamilyRaw_add_one]
      exact (schreierFamilyRaw_subset_add_of_isAlmostSubset prev hprev_lt
        (Classical.choose_spec halm)).trans (fun _ h ↦ mem_schreierStep_of_mem h)
  let st : ∀ n : ℕ, State n :=
    Nat.rec ⟨Order.succ (g 0), hβ.succ_lt (hg_lt 0), ⟨g 0, rfl⟩, Order.lt_succ (g 0)⟩ step
  let s : ℕ → Ordinal.{0} := fun n ↦ (st n).1
  refine ⟨s, fun n ↦ (st n).2.2.1, strictMono_nat_of_lt_succ fun n ↦ (hstep_prop n (st n)).1, ?_,
    fun n ↦ (hstep_prop n (st n)).2⟩
  refine le_antisymm (Ordinal.iSup_le fun n ↦ (st n).2.1.le) ?_
  rw [← hg_sup]
  exact Ordinal.iSup_le fun n ↦ (st n).2.2.2.le.trans (Ordinal.le_iSup s n)

/-- Canonical approximating system `defaultApproxSystem : ApproxSystem` constructed by
transfinite recursion on countable limit ordinals `< ω₁`. -/
noncomputable def defaultApproxSystem : ApproxSystem := by
  classical
  let stepFn : ∀ (β : Ordinal.{0}) (prev : Ordinal.{0} → ℕ → Ordinal.{0}), ℕ → Ordinal.{0} :=
    fun β prev ↦
      if hβ₁ : β < ω₁ then
        if hβ : Order.IsSuccLimit β then
          if hex : ∃ (hlt : ∀ μ : Ordinal.{0}, Order.IsSuccLimit μ → ∀ n : ℕ, prev μ n < μ)
              (hiSup : ∀ μ < β, Order.IsSuccLimit μ → ⨆ n : ℕ, prev μ n = μ), True
          then
            Classical.choose (exists_approxSeq_of_prev prev (Classical.choose hex) hβ₁ hβ
              (Classical.choose (Classical.choose_spec hex)))
          else fun _ ↦ 0
        else fun _ ↦ 0
      else fun _ ↦ 0
  let approx : Ordinal.{0} → ℕ → Ordinal.{0} :=
    WellFounded.fix Ordinal.lt_wf fun β rec ↦
      stepFn β fun μ n ↦ if hμβ : μ < β then rec μ hμβ n else 0
  have happrox_eq : ∀ β : Ordinal.{0},
      approx β = stepFn β fun μ n ↦ if hμβ : μ < β then approx μ n else 0 :=
    fun β ↦ WellFounded.fix_eq Ordinal.lt_wf _ β
  have hlt_all : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx β n < β := by
    intro β
    induction β using Ordinal.lt_wf.induction with
    | ind β ih =>
      intro hβ n
      rw [happrox_eq β]
      dsimp only [stepFn]
      by_cases hβ₁ : β < ω₁
      · simp only [hβ₁, hβ, ↓reduceDIte]
        split_ifs with hex
        · set s := Classical.choose (exists_approxSeq_of_prev _ (Classical.choose hex) hβ₁ hβ
            (Classical.choose (Classical.choose_spec hex)))
          have hs_spec := Classical.choose_spec (exists_approxSeq_of_prev _
            (Classical.choose hex) hβ₁ hβ (Classical.choose (Classical.choose_spec hex)))
          calc s n < s (n + 1) := hs_spec.2.1 (Nat.lt_succ_self n)
            _ ≤ ⨆ m : ℕ, s m := Ordinal.le_iSup s (n + 1)
            _ = β := hs_spec.2.2.1
        · exact hβ.pos
      · simp only [hβ₁, ↓reduceDIte]
        exact hβ.pos
  have hprop : ∀ β < ω₁, Order.IsSuccLimit β →
      (∀ n : ℕ, ∃ γ : Ordinal.{0}, approx β n = Order.succ γ) ∧
      StrictMono (approx β) ∧
      (⨆ n : ℕ, approx β n = β) ∧
      (∀ n : ℕ, SchreierFamilyRaw approx (approx β n) ⊆
        SchreierFamilyRaw approx (approx β (n + 1))) := by
    intro β
    induction β using Ordinal.lt_wf.induction with
    | ind β ih =>
      intro hβ₁ hβ
      let prev : Ordinal.{0} → ℕ → Ordinal.{0} :=
        fun μ n ↦ if hμβ : μ < β then approx μ n else 0
      have hprev_lt : ∀ μ : Ordinal.{0}, Order.IsSuccLimit μ → ∀ n : ℕ, prev μ n < μ := by
        intro μ hμ n
        dsimp only [prev]
        split_ifs with hμβ
        · exact hlt_all μ hμ n
        · exact hμ.pos
      have hprev_iSup : ∀ μ < β, Order.IsSuccLimit μ → ⨆ n : ℕ, prev μ n = μ := by
        intro μ hμβ hμ
        have heq : prev μ = approx μ := by ext n; simp [prev, hμβ]
        rw [heq]
        exact (ih μ hμβ (hμβ.trans hβ₁) hμ).2.2.1
      have hex : ∃ (hlt' : ∀ μ : Ordinal.{0}, Order.IsSuccLimit μ → ∀ n : ℕ, prev μ n < μ)
          (hiSup' : ∀ μ < β, Order.IsSuccLimit μ → ⨆ n : ℕ, prev μ n = μ), True :=
        ⟨hprev_lt, hprev_iSup, trivial⟩
      have hβ_eq : approx β =
          Classical.choose (exists_approxSeq_of_prev prev (Classical.choose hex) hβ₁ hβ
            (Classical.choose (Classical.choose_spec hex))) := by
        rw [happrox_eq β]
        dsimp only [stepFn]
        simp only [hβ₁, hβ, ↓reduceDIte]
        split_ifs with hex'
        · rfl
        · exact absurd hex hex'
      have hs_spec := Classical.choose_spec (exists_approxSeq_of_prev prev
        (Classical.choose hex) hβ₁ hβ (Classical.choose (Classical.choose_spec hex)))
      rw [hβ_eq]
      refine ⟨hs_spec.1, hs_spec.2.1, hs_spec.2.2.1, fun n ↦ ?_⟩
      have hlt1 : approx β n < β := hlt_all β hβ n
      have hlt2 : approx β (n + 1) < β := hlt_all β hβ (n + 1)
      have heq1 : SchreierFamilyRaw approx (approx β n) =
          SchreierFamilyRaw prev (approx β n) :=
        schreierFamilyRaw_eq_of_eq_on_le hlt_all hprev_lt _ fun ν hν _ ↦ by
          simp [prev, hν.trans_lt hlt1]
      have heq2 : SchreierFamilyRaw approx (approx β (n + 1)) =
          SchreierFamilyRaw prev (approx β (n + 1)) :=
        schreierFamilyRaw_eq_of_eq_on_le hlt_all hprev_lt _ fun ν hν _ ↦ by
          simp [prev, hν.trans_lt hlt2]
      rw [← hβ_eq, heq1, heq2, hβ_eq]
      exact hs_spec.2.2.2 n
  exact
    { approx := approx
      approx_lt := hlt_all
      isSucc := fun β hβ₁ hβ ↦ (hprop β hβ₁ hβ).1
      strictMono := fun β hβ₁ hβ ↦ (hprop β hβ₁ hβ).2.1
      iSup_eq := fun β hβ₁ hβ ↦ (hprop β hβ₁ hβ).2.2.1
      schreier_mono := fun β hβ₁ hβ ↦ (hprop β hβ₁ hβ).2.2.2 }

noncomputable instance : Nonempty ApproxSystem := ⟨defaultApproxSystem⟩

/-- Condition A (`main.tex:257-259`, `main.tex:382-384`): there exists a subset `ℋ` of monotone
functions `ℕ → ℕ` of cardinality `ℵ₁` that is not uniformly bounded. -/
def ConditionA : Prop :=
  ∃ ℋ : Set (ℕ → ℕ), (∀ h ∈ ℋ, Monotone h) ∧ #ℋ = Cardinal.aleph 1 ∧ ¬ IsUniformlyBounded ℋ

theorem conditionA_def :
    ConditionA ↔
      ∃ ℋ : Set (ℕ → ℕ), (∀ h ∈ ℋ, Monotone h) ∧ #ℋ = Cardinal.aleph 1 ∧ ¬ IsUniformlyBounded ℋ :=
  Iff.rfl

/-- Condition A is equivalent to `Cardinal.boundingNumber = ℵ₁` ($\mathfrak{b} = \aleph_1$). -/
theorem conditionA_iff_boundingNumber_eq_aleph_one :
    ConditionA ↔ Cardinal.boundingNumber = Cardinal.aleph 1 := by
  constructor
  · rintro ⟨ℋ, _, hcard, hunb⟩
    rw [isUniformlyBounded_iff_isEventuallyBoundedSeq] at hunb
    refine le_antisymm ?_ Cardinal.aleph_one_le_boundingNumber
    exact hcard ▸ Cardinal.boundingNumber_le_of_not_isEventuallyBoundedSeq hunb
  · intro hb
    obtain ⟨ℱ, hunb, hcard⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq
    rw [hb] at hcard
    let liftMono : (ℕ → ℕ) → (ℕ → ℕ) := fun f n ↦ (Finset.Iic n).sup f
    let ℋ : Set (ℕ → ℕ) := liftMono '' ℱ
    have hℋ_mono : ∀ h ∈ ℋ, Monotone h := by
      rintro _ ⟨f, _, rfl⟩ a b hab
      exact Finset.sup_mono (Finset.Iic_subset_Iic.mpr hab)
    have hℋ_unb : ¬ IsUniformlyBounded ℋ := by
      rw [isUniformlyBounded_iff_isEventuallyBoundedSeq]
      intro heb
      apply hunb
      obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp heb
      rw [Topology.isEventuallyBoundedSeq_iff]
      refine ⟨g, fun f hf ↦ ?_⟩
      refine (hg (liftMono f) ⟨f, hf, rfl⟩).mono fun n hn ↦ ?_
      exact (Finset.le_sup (f := f) (Finset.mem_Iic.mpr le_rfl)).trans hn
    have hℋ_le : #ℋ ≤ Cardinal.aleph 1 := hcard ▸ Cardinal.mk_image_le
    have hℋ_ge : Cardinal.aleph 1 ≤ #ℋ := by
      rw [isUniformlyBounded_iff_isEventuallyBoundedSeq] at hℋ_unb
      exact hb ▸ Cardinal.boundingNumber_le_of_not_isEventuallyBoundedSeq hℋ_unb
    exact ⟨ℋ, hℋ_mono, le_antisymm hℋ_le hℋ_ge, hℋ_unb⟩

/-- The Continuum Hypothesis (`𝔠 = ℵ₁`) implies Condition A (`main.tex:261`, `main.tex:381`). -/
theorem conditionA_of_continuumHypothesis (hch : Cardinal.ContinuumHypothesis) : ConditionA := by
  rw [conditionA_iff_boundingNumber_eq_aleph_one]
  refine le_antisymm ?_ Cardinal.aleph_one_le_boundingNumber
  exact Cardinal.boundingNumber_le_continuum.trans_eq (Cardinal.continuumHypothesis_iff.mp hch)

private lemma le_treeRankRaw_add_nat {approx : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hlt : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx β n < β)
    (n m : ℕ) (α : Ordinal.{0}) :
    m ≤ treeRankRaw approx hlt n (α + (m : Ordinal.{0})) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, treeRankRaw, Ordinal.limitRecOn_add_one]
    exact Nat.succ_le_succ ih

/-- Lemma 4.3 (`\label{Choose_approx}`, `main.tex:391-404`): given a family `ℋ` of monotone
functions `ℕ → ℕ` and a bijection `φ` from countable limit ordinals `< ω₁` to `ℋ`, there exists
`sys : ApproxSystem` such that `F(n, β) ≥ (φ β)(n)` for every countable limit ordinal `β < ω₁`
and every `n : ℕ`. -/
theorem exists_approxSystem_treeRank_ge
    {ℋ : Set (ℕ → ℕ)} (hℋ_mono : ∀ h ∈ ℋ, Monotone h)
    (φ : {β : Ordinal.{0} // β < ω₁ ∧ Order.IsSuccLimit β} ≃ ℋ) :
    ∃ sys : ApproxSystem, ∀ (β : Ordinal.{0}) (hβ₁ : β < ω₁) (hβ : Order.IsSuccLimit β)
      (n : ℕ), (φ ⟨β, hβ₁, hβ⟩).1 n ≤ treeRank sys n β := by
  classical
  let stepFn : ∀ (β : Ordinal.{0}) (prev : Ordinal.{0} → ℕ → Ordinal.{0}), ℕ → Ordinal.{0} :=
    fun β prev ↦
      if hβ₁ : β < ω₁ then
        if hβ : Order.IsSuccLimit β then
          if hex : ∃ (hlt : ∀ μ : Ordinal.{0}, Order.IsSuccLimit μ → ∀ n : ℕ, prev μ n < μ)
              (hiSup : ∀ μ < β, Order.IsSuccLimit μ → ⨆ n : ℕ, prev μ n = μ), True
          then
            let s := Classical.choose (exists_approxSeq_of_prev prev (Classical.choose hex) hβ₁ hβ
              (Classical.choose (Classical.choose_spec hex)))
            fun n ↦ s n + ((φ ⟨β, hβ₁, hβ⟩).1 n : Ordinal.{0})
          else fun _ ↦ 0
        else fun _ ↦ 0
      else fun _ ↦ 0
  let approx : Ordinal.{0} → ℕ → Ordinal.{0} :=
    WellFounded.fix Ordinal.lt_wf fun β rec ↦
      stepFn β fun μ n ↦ if hμβ : μ < β then rec μ hμβ n else 0
  have happrox_eq : ∀ β : Ordinal.{0},
      approx β = stepFn β fun μ n ↦ if hμβ : μ < β then approx μ n else 0 :=
    fun β ↦ WellFounded.fix_eq Ordinal.lt_wf _ β
  have hlt_all : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx β n < β := by
    intro β
    induction β using Ordinal.lt_wf.induction with
    | ind β ih =>
      intro hβ n
      rw [happrox_eq β]
      dsimp only [stepFn]
      by_cases hβ₁ : β < ω₁
      · simp only [hβ₁, hβ, ↓reduceDIte]
        split_ifs with hex
        · set s := Classical.choose (exists_approxSeq_of_prev _ (Classical.choose hex) hβ₁ hβ
            (Classical.choose (Classical.choose_spec hex)))
          have hs_spec := Classical.choose_spec (exists_approxSeq_of_prev _
            (Classical.choose hex) hβ₁ hβ (Classical.choose (Classical.choose_spec hex)))
          have hs_lt : s n < β := by
            calc s n < s (n + 1) := hs_spec.2.1 (Nat.lt_succ_self n)
              _ ≤ ⨆ m : ℕ, s m := Ordinal.le_iSup s (n + 1)
              _ = β := hs_spec.2.2.1
          exact isSuccLimit_add_nat_lt hβ hs_lt _
        · exact hβ.pos
      · simp only [hβ₁, ↓reduceDIte]
        exact hβ.pos
  have hprop : ∀ β < ω₁, Order.IsSuccLimit β →
      (∀ n : ℕ, ∃ γ : Ordinal.{0}, approx β n = Order.succ γ) ∧
      StrictMono (approx β) ∧
      (⨆ n : ℕ, approx β n = β) ∧
      (∀ n : ℕ, SchreierFamilyRaw approx (approx β n) ⊆
        SchreierFamilyRaw approx (approx β (n + 1))) ∧
      (∀ (hβ₁ : β < ω₁) (hβ : Order.IsSuccLimit β) (n : ℕ),
        (φ ⟨β, hβ₁, hβ⟩).1 n ≤ treeRankRaw approx hlt_all n β) := by
    intro β
    induction β using Ordinal.lt_wf.induction with
    | ind β ih =>
      intro hβ₁ hβ
      let prev : Ordinal.{0} → ℕ → Ordinal.{0} :=
        fun μ n ↦ if hμβ : μ < β then approx μ n else 0
      have hprev_lt : ∀ μ : Ordinal.{0}, Order.IsSuccLimit μ → ∀ n : ℕ, prev μ n < μ := by
        intro μ hμ n
        dsimp only [prev]
        split_ifs with hμβ
        · exact hlt_all μ hμ n
        · exact hμ.pos
      have hprev_iSup : ∀ μ < β, Order.IsSuccLimit μ → ⨆ n : ℕ, prev μ n = μ := by
        intro μ hμβ hμ
        have heq : prev μ = approx μ := by ext n; simp [prev, hμβ]
        rw [heq]
        exact (ih μ hμβ (hμβ.trans hβ₁) hμ).2.2.1
      have hex : ∃ (hlt' : ∀ μ : Ordinal.{0}, Order.IsSuccLimit μ → ∀ n : ℕ, prev μ n < μ)
          (hiSup' : ∀ μ < β, Order.IsSuccLimit μ → ⨆ n : ℕ, prev μ n = μ), True :=
        ⟨hprev_lt, hprev_iSup, trivial⟩
      have hβ_eq : approx β =
          fun n ↦ Classical.choose (exists_approxSeq_of_prev prev (Classical.choose hex) hβ₁ hβ
            (Classical.choose (Classical.choose_spec hex))) n +
            ((φ ⟨β, hβ₁, hβ⟩).1 n : Ordinal.{0}) := by
        rw [happrox_eq β]
        dsimp only [stepFn]
        simp only [hβ₁, hβ, ↓reduceDIte]
        split_ifs with hex'
        · rfl
        · exact absurd hex hex'
      set s := Classical.choose (exists_approxSeq_of_prev prev (Classical.choose hex) hβ₁ hβ
        (Classical.choose (Classical.choose_spec hex)))
      have hs_spec := Classical.choose_spec (exists_approxSeq_of_prev prev
        (Classical.choose hex) hβ₁ hβ (Classical.choose (Classical.choose_spec hex)))
      let sys_s : ApproxSystemUpTo β :=
        { approx := fun μ n ↦ if μ = β then s n else prev μ n
          approx_lt := fun μ hμ n ↦ by
            by_cases h : μ = β
            · subst h; simp only [↓reduceIte]
              calc s n < s (n + 1) := hs_spec.2.1 (Nat.lt_succ_self n)
                _ ≤ ⨆ m : ℕ, s m := Ordinal.le_iSup s (n + 1)
                _ = μ := hs_spec.2.2.1
            · simp only [h, ↓reduceIte]; exact hprev_lt μ hμ n
          isSucc := fun μ hμ_le hμ₁ hμ n ↦ by
            by_cases h : μ = β
            · subst h; simp only [↓reduceIte]; exact hs_spec.1 n
            · simp only [h, ↓reduceIte]
              have hμβ : μ < β := lt_of_le_of_ne hμ_le h
              simp only [prev, hμβ, ↓reduceDIte]
              exact (ih μ hμβ hμ₁ hμ).1 n
          strictMono := fun μ hμ_le hμ₁ hμ ↦ by
            by_cases h : μ = β
            · subst h; simp only [↓reduceIte]; exact hs_spec.2.1
            · simp only [h, ↓reduceIte]
              have hμβ : μ < β := lt_of_le_of_ne hμ_le h
              simp only [prev, hμβ, ↓reduceDIte]
              exact (ih μ hμβ hμ₁ hμ).2.1
          iSup_eq := fun μ hμ_le hμ₁ hμ ↦ by
            by_cases h : μ = β
            · subst h; simp only [↓reduceIte]; exact hs_spec.2.2.1
            · simp only [h, ↓reduceIte]
              have hμβ : μ < β := lt_of_le_of_ne hμ_le h
              simp only [prev, hμβ, ↓reduceDIte]
              exact (ih μ hμβ hμ₁ hμ).2.2.1
          schreier_mono := fun μ hμ_le hμ₁ hμ n ↦ by
            have hlt_s : ∀ ν : Ordinal.{0}, Order.IsSuccLimit ν → ∀ k : ℕ,
                (if ν = β then s k else prev ν k) < ν := by
              intro ν hν k
              by_cases h : ν = β
              · subst h; simp only [↓reduceIte]
                calc s k < s (k + 1) := hs_spec.2.1 (Nat.lt_succ_self k)
                  _ ≤ ⨆ m : ℕ, s m := Ordinal.le_iSup s (k + 1)
                  _ = ν := hs_spec.2.2.1
              · simp only [h, ↓reduceIte]; exact hprev_lt ν hν k
            by_cases h : μ = β
            · subst h; simp only [↓reduceIte]
              have hlt1 : s n < μ := by
                calc s n < s (n + 1) := hs_spec.2.1 (Nat.lt_succ_self n)
                  _ ≤ ⨆ m : ℕ, s m := Ordinal.le_iSup s (n + 1)
                  _ = μ := hs_spec.2.2.1
              have hlt2 : s (n + 1) < μ := by
                calc s (n + 1) < s (n + 2) := hs_spec.2.1 (Nat.lt_succ_self (n + 1))
                  _ ≤ ⨆ m : ℕ, s m := Ordinal.le_iSup s (n + 2)
                  _ = μ := hs_spec.2.2.1
              have heq1 : SchreierFamilyRaw (fun ν k ↦ if ν = μ then s k else prev ν k) (s n) =
                  SchreierFamilyRaw prev (s n) :=
                schreierFamilyRaw_eq_of_eq_on_le hlt_s hprev_lt _ fun ν hν _ ↦ by
                  simp [ne_of_lt (hν.trans_lt hlt1)]
              have heq2 : SchreierFamilyRaw (fun ν k ↦ if ν = μ then s k else prev ν k)
                  (s (n + 1)) = SchreierFamilyRaw prev (s (n + 1)) :=
                schreierFamilyRaw_eq_of_eq_on_le hlt_s hprev_lt _ fun ν hν _ ↦ by
                  simp [ne_of_lt (hν.trans_lt hlt2)]
              rw [heq1, heq2]
              exact hs_spec.2.2.2 n
            · simp only [h, ↓reduceIte]
              have hμβ : μ < β := lt_of_le_of_ne hμ_le h
              have hlt1 : prev μ n < β := (hprev_lt μ hμ n).trans hμβ
              have hlt2 : prev μ (n + 1) < β := (hprev_lt μ hμ (n + 1)).trans hμβ
              have heq1 : SchreierFamilyRaw (fun ν k ↦ if ν = β then s k else prev ν k)
                  (prev μ n) = SchreierFamilyRaw prev (prev μ n) :=
                schreierFamilyRaw_eq_of_eq_on_le hlt_s hprev_lt _ fun ν hν _ ↦ by
                  simp [ne_of_lt (hν.trans_lt hlt1)]
              have heq2 : SchreierFamilyRaw (fun ν k ↦ if ν = β then s k else prev ν k)
                  (prev μ (n + 1)) = SchreierFamilyRaw prev (prev μ (n + 1)) :=
                schreierFamilyRaw_eq_of_eq_on_le hlt_s hprev_lt _ fun ν hν _ ↦ by
                  simp [ne_of_lt (hν.trans_lt hlt2)]
              rw [heq1, heq2]
              have h1 : prev μ n = approx μ n := by simp [prev, hμβ]
              have h2 : prev μ (n + 1) = approx μ (n + 1) := by simp [prev, hμβ]
              have hlt1' : approx μ n < β := (hlt_all μ hμ n).trans hμβ
              have hlt2' : approx μ (n + 1) < β := (hlt_all μ hμ (n + 1)).trans hμβ
              have heq1' : SchreierFamilyRaw prev (prev μ n) =
                  SchreierFamilyRaw approx (approx μ n) := by
                rw [h1]
                exact schreierFamilyRaw_eq_of_eq_on_le hprev_lt hlt_all _ fun ν hν _ ↦ by
                  simp [prev, hν.trans_lt hlt1']
              have heq2' : SchreierFamilyRaw prev (prev μ (n + 1)) =
                  SchreierFamilyRaw approx (approx μ (n + 1)) := by
                rw [h2]
                exact schreierFamilyRaw_eq_of_eq_on_le hprev_lt hlt_all _ fun ν hν _ ↦ by
                  simp [prev, hν.trans_lt hlt2']
              rw [heq1', heq2']
              exact (ih μ hμβ hμ₁ hμ).2.2.2.1 n }
      let sys_shift := sys_s.shiftAt β le_rfl hβ (φ ⟨β, hβ₁, hβ⟩).1
        (hℋ_mono _ (φ ⟨β, hβ₁, hβ⟩).2)
      have hshift_eq_le : ∀ μ ≤ β, Order.IsSuccLimit μ → sys_shift.approx μ = approx μ := by
        intro μ hμ_le hμ
        ext n
        dsimp only [sys_shift, ApproxSystemUpTo.shiftAt, sys_s]
        by_cases h : μ = β
        · subst h; simp [hβ_eq]
        · have hμβ : μ < β := lt_of_le_of_ne hμ_le h
          simp [h, prev, hμβ]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro n
        rw [← hshift_eq_le β le_rfl hβ]
        exact sys_shift.isSucc β le_rfl hβ₁ hβ n
      · rw [← hshift_eq_le β le_rfl hβ]
        exact sys_shift.strictMono β le_rfl hβ₁ hβ
      · rw [← hshift_eq_le β le_rfl hβ]
        exact sys_shift.iSup_eq β le_rfl hβ₁ hβ
      · intro n
        have hlt1 : approx β n < β := hlt_all β hβ n
        have hlt2 : approx β (n + 1) < β := hlt_all β hβ (n + 1)
        have heq1 : SchreierFamilyRaw approx (approx β n) =
            SchreierFamilyRaw sys_shift.approx (sys_shift.approx β n) := by
          have happ1 : sys_shift.approx β n = approx β n := hshift_eq_le β le_rfl hβ ▸ rfl
          rw [happ1]
          exact schreierFamilyRaw_eq_of_eq_on_le hlt_all sys_shift.approx_lt _
            fun ν hν hν_lim ↦ (hshift_eq_le ν (hν.trans hlt1.le) hν_lim).symm
        have heq2 : SchreierFamilyRaw approx (approx β (n + 1)) =
            SchreierFamilyRaw sys_shift.approx (sys_shift.approx β (n + 1)) := by
          have happ2 : sys_shift.approx β (n + 1) = approx β (n + 1) :=
            hshift_eq_le β le_rfl hβ ▸ rfl
          rw [happ2]
          exact schreierFamilyRaw_eq_of_eq_on_le hlt_all sys_shift.approx_lt _
            fun ν hν hν_lim ↦ (hshift_eq_le ν (hν.trans hlt2.le) hν_lim).symm
        rw [heq1, heq2]
        exact sys_shift.schreier_mono β le_rfl hβ₁ hβ n
      · intro hβ₁' hβ' n
        have hφeq : (φ ⟨β, hβ₁', hβ'⟩).1 n = (φ ⟨β, hβ₁, hβ⟩).1 n := rfl
        rw [hφeq, treeRankRaw, Ordinal.limitRecOn_limit _ _ _ _ hβ']
        have hle1 : (φ ⟨β, hβ₁, hβ⟩).1 n ≤
            treeRankRaw approx hlt_all n (s n + ((φ ⟨β, hβ₁, hβ⟩).1 n : Ordinal.{0})) :=
          le_treeRankRaw_add_nat hlt_all n _ (s n)
        have hle2 : treeRankRaw approx hlt_all n (s n + ((φ ⟨β, hβ₁, hβ⟩).1 n : Ordinal.{0})) ≤
            (Finset.Iic n).sup fun m ↦ treeRankRaw approx hlt_all n (approx β m) := by
          have happ : approx β n = s n + ((φ ⟨β, hβ₁, hβ⟩).1 n : Ordinal.{0}) :=
            congrFun hβ_eq n
          rw [← happ]
          exact Finset.le_sup (f := fun m ↦ treeRankRaw approx hlt_all n (approx β m))
            (Finset.mem_Iic.mpr le_rfl)
        exact hle1.trans hle2
  let sys : ApproxSystem :=
    { approx := approx
      approx_lt := hlt_all
      isSucc := fun β hβ₁ hβ ↦ (hprop β hβ₁ hβ).1
      strictMono := fun β hβ₁ hβ ↦ (hprop β hβ₁ hβ).2.1
      iSup_eq := fun β hβ₁ hβ ↦ (hprop β hβ₁ hβ).2.2.1
      schreier_mono := fun β hβ₁ hβ ↦ (hprop β hβ₁ hβ).2.2.2.1 }
  refine ⟨sys, fun β hβ₁ hβ n ↦ ?_⟩
  rw [← treeRankRaw_eq_treeRank sys n β]
  exact (hprop β hβ₁ hβ).2.2.2.2 hβ₁ hβ n

private lemma cardinalMk_countable_limit_ordinals :
    #{β : Ordinal.{0} // β < ω₁ ∧ Order.IsSuccLimit β} = Cardinal.aleph 1 := by
  refine le_antisymm ?_ ?_
  · have hle : #{β : Ordinal.{0} // β < ω₁ ∧ Order.IsSuccLimit β} ≤ #(Set.Iio ω₁) :=
      Cardinal.mk_subtype_mono fun _ h ↦ h.1
    simpa [Ordinal.cardinalMk_Iio] using hle
  · let f : Ordinal.{0} → Ordinal.{0} := fun α ↦ ω * (α + 1)
    have hf_strict : StrictMono f := fun a b hab ↦
      mul_lt_mul_of_pos_left (by simpa using add_nat_lt_add_nat_of_lt hab 1 : a + 1 < b + 1)
        Ordinal.omega0_pos
    have hf_lim : ∀ α : Ordinal.{0}, Order.IsSuccLimit (f α) := fun α ↦
      Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (by simp)
    have hf_lt : ∀ α < ω₁, f α < ω₁ := by
      intro α hα
      rw [← Cardinal.ord_aleph 1, Cardinal.lt_ord] at hα ⊢
      dsimp only [f]
      rw [Ordinal.card_mul, Ordinal.card_omega0, Ordinal.card_add, Ordinal.card_one]
      have h1 : α.card + 1 < Cardinal.aleph 1 :=
        Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) hα
          (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one)
      exact Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_aleph 1)
        Cardinal.aleph0_lt_aleph_one h1
    let g : Set.Iio ω₁ → {β : Ordinal.{0} // β < ω₁ ∧ Order.IsSuccLimit β} :=
      fun x ↦ ⟨f x.1, hf_lt x.1 x.2, hf_lim x.1⟩
    have hg_inj : Function.Injective g := fun x y hxy ↦
      Subtype.ext (hf_strict.injective (congrArg Subtype.val hxy))
    have hle := Cardinal.mk_le_of_injective hg_inj
    simpa [Ordinal.cardinalMk_Iio] using hle

/-- Consequence of Condition A and Lemma 4.3 (`main.tex:418`): assuming `ConditionA`, there
exists `sys : ApproxSystem` for which `H_{ω₁} = treeRankFamily sys (Set.Iio ω₁)` is not
uniformly bounded. -/
theorem exists_approxSystem_not_isUniformlyBounded (hA : ConditionA) :
    ∃ sys : ApproxSystem, ¬ IsUniformlyBounded (treeRankFamily sys (Set.Iio ω₁)) := by
  obtain ⟨ℋ, hℋ_mono, hcard, hunb⟩ := hA
  have hcard_eq :
      Cardinal.lift.{0, 1} #{β : Ordinal.{0} // β < ω₁ ∧ Order.IsSuccLimit β} =
        Cardinal.lift.{1, 0} #ℋ := by
    rw [cardinalMk_countable_limit_ordinals, hcard]
    simp
  obtain ⟨φ⟩ := Cardinal.lift_mk_eq'.mp hcard_eq
  obtain ⟨sys, hge⟩ := exists_approxSystem_treeRank_ge hℋ_mono φ
  refine ⟨sys, fun hbdd ↦ hunb ?_⟩
  obtain ⟨g, hg_mono, hg⟩ := isUniformlyBounded_iff.mp hbdd
  rw [isUniformlyBounded_iff]
  refine ⟨g, hg_mono, fun h hh ↦ ?_⟩
  obtain ⟨x, hx⟩ := φ.surjective ⟨h, hh⟩
  obtain ⟨β, hβ₁, hβ⟩ := x
  obtain ⟨N, hN⟩ := hg (fun n ↦ treeRank sys n β)
    (treeRankFamily_def sys (Set.Iio ω₁) ▸ ⟨β, hβ₁, rfl⟩)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hval : (φ ⟨β, hβ₁, hβ⟩).1 n = h n := congrFun (congrArg Subtype.val hx) n
  exact (hval ▸ hge β hβ₁ hβ n).trans_lt (hN n hn)

/-! ### Section 6: Negation of Condition A, $G(n, \alpha)$, and $S_{\omega_1}$ -/

private theorem schreierFamily_eq_raw (sys : ApproxSystem) (α : Ordinal.{0}) :
    SchreierFamily sys α = SchreierFamilyRaw sys.approx α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [schreierFamily_zero, schreierFamilyRaw_zero]
  | add_one γ ih => rw [schreierFamily_add_one, schreierFamilyRaw_add_one, ih]
  | limit β hβ ih =>
    ext E
    simp only [schreierFamily_limit sys hβ, schreierFamilyRaw_limit sys.approx hβ,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hm, hE⟩
      exact ⟨m, hm, sys.approx_lt β hβ m, (ih _ (sys.approx_lt β hβ m)) ▸ hE⟩
    · rintro ⟨m, hm, hlt, hE⟩
      exact ⟨m, hm, (ih _ hlt) ▸ hE⟩

/-- Every Schreier family `S_α` (`α < ω₁`) omits sufficiently long intervals `[n, m]`
(`main.tex:431-440`). -/
theorem exists_Icc_notMem_schreierFamily (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ Finset.Icc n m ∉ SchreierFamily sys α := by
  induction α using Ordinal.limitRecOn generalizing n with
  | zero =>
    refine ⟨n + 1, Nat.le_succ n, ?_⟩
    rw [schreierFamily_zero, mem_schreierZero_iff, Nat.card_Icc]
    omega
  | add_one γ ih =>
    have hγ : γ < ω₁ := (Order.lt_succ γ).trans hα
    let t : ℕ → ℕ := Nat.rec n fun _ prev ↦ Classical.choose (ih hγ (prev + 1)) + 1
    have ht_spec : ∀ r : ℕ, t r + 1 ≤ t (r + 1) ∧
        Finset.Icc (t r + 1) (t (r + 1) - 1) ∉ SchreierFamily sys γ := by
      intro r
      have hspec := Classical.choose_spec (ih hγ (t r + 1))
      have hstep : t (r + 1) = Classical.choose (ih hγ (t r + 1)) + 1 := rfl
      rw [hstep]
      refine ⟨by omega, ?_⟩
      simpa [Nat.add_sub_cancel] using hspec.2
    have ht_mono : Monotone t := monotone_nat_of_le_succ fun r ↦ by
      have := (ht_spec r).1; omega
    have hn_le_t : ∀ r : ℕ, n ≤ t r := fun r ↦ ht_mono (Nat.zero_le r)
    refine ⟨t (n + 1), hn_le_t (n + 1), ?_⟩
    intro hmem
    rw [schreierFamily_add_one, mem_schreierStep_iff] at hmem
    obtain ⟨k, B, hB, hmin, hlt, hunion⟩ := hmem
    have hn_mem : n ∈ Finset.Icc n (t (n + 1)) := Finset.mem_Icc.mpr ⟨le_rfl, hn_le_t (n + 1)⟩
    rw [← hunion, Finset.mem_biUnion] at hn_mem
    obtain ⟨i₀, _, hi₀⟩ := hn_mem
    have hk_le : k ≤ n + 1 := hmin i₀ n hi₀
    have hchoose : ∀ r : Fin (n + 2), ∃ i : Fin k, t r ∈ B i := by
      intro r
      have hr_mem : t r ∈ Finset.Icc n (t (n + 1)) :=
        Finset.mem_Icc.mpr ⟨hn_le_t r, ht_mono (Nat.lt_succ_iff.mp r.2)⟩
      rw [← hunion, Finset.mem_biUnion] at hr_mem
      obtain ⟨i, _, hi⟩ := hr_mem
      exact ⟨i, hi⟩
    let f : Fin (n + 2) → Fin k := fun r ↦ Classical.choose (hchoose r)
    have hf_mem : ∀ r : Fin (n + 2), t r ∈ B (f r) := fun r ↦ Classical.choose_spec (hchoose r)
    have hcard_lt : Fintype.card (Fin k) < Fintype.card (Fin (n + 2)) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨r₁, r₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    wlog hlt_r : r₁ < r₂ generalizing r₁ r₂
    · exact this r₂ r₁ hne.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt_r) hne.symm)
    have hsub : Finset.Icc (t r₁ + 1) (t (r₁ + 1) - 1) ⊆ B (f r₁) := by
      intro y hy
      rw [Finset.mem_Icc] at hy
      have hy_mem : y ∈ Finset.Icc n (t (n + 1)) := by
        rw [Finset.mem_Icc]
        refine ⟨(hn_le_t r₁).trans (by omega), ?_⟩
        exact (by omega : y ≤ t (r₁ + 1)).trans (ht_mono (by omega : (r₁ : ℕ) + 1 ≤ n + 1))
      rw [← hunion, Finset.mem_biUnion] at hy_mem
      obtain ⟨j, _, hyj⟩ := hy_mem
      have hj_eq : j = f r₁ := by
        rcases lt_trichotomy j (f r₁) with hj_lt | rfl | hj_gt
        · exfalso
          have hord := (GreedyBasis.finsetLt_iff _ _).mp (hlt j (f r₁) hj_lt) y hyj
            (t r₁) (hf_mem r₁)
          omega
        · rfl
        · exfalso
          have hfr₂ : t r₂ ∈ B (f r₁) := hfeq ▸ hf_mem r₂
          have hord := (GreedyBasis.finsetLt_iff _ _).mp (hlt (f r₁) j hj_gt) (t r₂) hfr₂ y hyj
          have ht_le : t (r₁ + 1) ≤ t r₂ := ht_mono (by omega : (r₁ : ℕ) + 1 ≤ r₂)
          omega
      exact hj_eq ▸ hyj
    exact (ht_spec r₁).2
      ((isHereditaryFamily_iff.mp (isHereditaryFamily_schreierFamily sys γ)) (hB (f r₁)) hsub)
  | limit β hβ ih =>
    have hlt_n := sys.approx_lt β hβ n
    obtain ⟨m, hm_ge, hm_not⟩ := ih (sys.approx β n) hlt_n (hlt_n.trans hα) n
    refine ⟨m, hm_ge, fun hmem ↦ ?_⟩
    rw [schreierFamily_limit sys hβ] at hmem
    obtain ⟨k, hk_min, hmem_k⟩ := hmem
    have hkn : k ≤ n := hk_min n (Finset.mem_Icc.mpr ⟨le_rfl, hm_ge⟩)
    have hmono_kn : ∀ d : ℕ,
        SchreierFamily sys (sys.approx β k) ⊆ SchreierFamily sys (sys.approx β (k + d)) := by
      intro d
      rw [schreierFamily_eq_raw, schreierFamily_eq_raw]
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Nat.add_succ, Nat.succ_eq_add_one]
        exact ihd.trans (sys.schreier_mono β hα hβ (k + d))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact hm_not (hmono_kn d hmem_k)

/-- Definition of `G(n, α)` (`main.tex:431-440`): the largest integer `m ≥ n` such that
`{n, n + 1, ..., m} ∈ S_α`. -/
noncomputable def intervalUpperBound (sys : ApproxSystem) (n : ℕ) (α : Ordinal.{0}) : ℕ :=
  by
    classical
    exact if hα : α < ω₁ then Nat.find (exists_Icc_notMem_schreierFamily sys hα n) - 1 else n

/-- Specification of `G(n, α)` (`main.tex:433-436`): for every `α < ω₁` and `n : ℕ`,
`n ≤ G(n, α)`, `[n, G(n, α)] ∈ S_α`, and `[n, G(n, α) + 1] ∉ S_α`. -/
theorem intervalUpperBound_spec (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) (n : ℕ) :
    n ≤ intervalUpperBound sys n α ∧
      Finset.Icc n (intervalUpperBound sys n α) ∈ SchreierFamily sys α ∧
      Finset.Icc n (intervalUpperBound sys n α + 1) ∉ SchreierFamily sys α := by
  classical
  have hdef : intervalUpperBound sys n α =
      Nat.find (exists_Icc_notMem_schreierFamily sys hα n) - 1 := by
    simp [intervalUpperBound, hα]
  set m := Nat.find (exists_Icc_notMem_schreierFamily sys hα n)
  have hm_spec : n ≤ m ∧ Finset.Icc n m ∉ SchreierFamily sys α :=
    Nat.find_spec (exists_Icc_notMem_schreierFamily sys hα n)
  have hm_ne_n : m ≠ n := by
    intro heq
    apply hm_spec.2
    rw [heq, Finset.Icc_self]
    exact singleton_mem_schreierFamily sys n α
  have hnm : n + 1 ≤ m := by omega
  have hm1_eq : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  rw [hdef]
  refine ⟨by omega, ?_, ?_⟩
  · by_contra hnot
    have hle := Nat.find_min' (exists_Icc_notMem_schreierFamily sys hα n) ⟨by omega, hnot⟩
    omega
  · rw [hm1_eq]
    exact hm_spec.2

/-- `n ↦ G(n, α)` is monotone (`main.tex:460`). -/
theorem monotone_intervalUpperBound (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    Monotone (fun n ↦ intervalUpperBound sys n α) := by
  intro n₁ n₂ hn
  obtain ⟨hn₁_le, _, hn₁_not⟩ := intervalUpperBound_spec sys hα n₁
  obtain ⟨hn₂_le, _, hn₂_not⟩ := intervalUpperBound_spec sys hα n₂
  by_contra hlt
  push Not at hlt
  have hsub : Finset.Icc n₂ (intervalUpperBound sys n₂ α + 1) ⊆
      Finset.Icc n₁ (intervalUpperBound sys n₁ α) := by
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  have hmem : Finset.Icc n₁ (intervalUpperBound sys n₁ α) ∈ SchreierFamily sys α :=
    (intervalUpperBound_spec sys hα n₁).2.1
  exact hn₂_not ((isHereditaryFamily_iff.mp (isHereditaryFamily_schreierFamily sys α)) hmem hsub)

/-- The family `H_{gen} = {n ↦ G(n, α) | α < ω₁}` (`main.tex:441`). -/
noncomputable def intervalBoundFamily (sys : ApproxSystem) : Set (ℕ → ℕ) :=
  (fun α n ↦ intervalUpperBound sys n α) '' Set.Iio ω₁

/-- Lemma 6.2 (`main.tex:442-447`): if Condition A fails, then `H_{gen}` is uniformly bounded. -/
theorem isUniformlyBounded_intervalBoundFamily (sys : ApproxSystem) (hnotA : ¬ ConditionA) :
    IsUniformlyBounded (intervalBoundFamily sys) := by
  by_contra hunb
  apply hnotA
  have hmono : ∀ h ∈ intervalBoundFamily sys, Monotone h := by
    rintro _ ⟨α, hα, rfl⟩
    exact monotone_intervalUpperBound sys hα
  have hle : #(intervalBoundFamily sys) ≤ Cardinal.aleph 1 := by
    have hlift : Cardinal.lift.{1, 0} #(intervalBoundFamily sys) ≤
        Cardinal.lift.{0, 1} #(Set.Iio ω₁) :=
      Cardinal.mk_image_le_lift
    rw [Ordinal.cardinalMk_Iio] at hlift
    simpa using hlift
  have hge : Cardinal.aleph 1 ≤ #(intervalBoundFamily sys) := by
    rw [isUniformlyBounded_iff_isEventuallyBoundedSeq] at hunb
    exact Cardinal.aleph_one_le_boundingNumber.trans
      (Cardinal.boundingNumber_le_of_not_isEventuallyBoundedSeq hunb)
  exact ⟨intervalBoundFamily sys, hmono, le_antisymm hle hge, hunb⟩

/-- Lemma 6.3 (`main.tex:452-462`): if Condition A fails, there exist an uncountable set
`A ⊆ Iio ω₁` (`#A = ℵ₁`) and a monotone function `g : ℕ → ℕ` such that
`G(n, α) ≤ g(n)` for all `n : ℕ` and all `α ∈ A`. -/
theorem exists_uncountable_intervalBound_le (sys : ApproxSystem) (hnotA : ¬ ConditionA) :
    ∃ (A : Set Ordinal.{0}) (g : ℕ → ℕ),
      A ⊆ Set.Iio ω₁ ∧ #A = Cardinal.aleph 1 ∧ Monotone g ∧
        ∀ α ∈ A, ∀ n : ℕ, intervalUpperBound sys n α ≤ g n := by
  obtain ⟨g₀, hg₀_mono, hg₀_bnd⟩ :=
    isUniformlyBounded_iff.mp (isUniformlyBounded_intervalBoundFamily sys hnotA)
  have hchoose : ∀ α : Set.Iio ω₁, ∃ N : ℕ, ∀ n > N, intervalUpperBound sys n α.1 < g₀ n :=
    fun α ↦ hg₀_bnd (fun n ↦ intervalUpperBound sys n α.1) ⟨α.1, α.2, rfl⟩
  let N_of : Set.Iio ω₁ → ℕ := fun α ↦ Classical.choose (hchoose α)
  have hN_spec : ∀ (α : Set.Iio ω₁) (n : ℕ), N_of α < n →
      intervalUpperBound sys n α.1 < g₀ n :=
    fun α n hn ↦ Classical.choose_spec (hchoose α) n hn
  let fiber : ULift.{1} ℕ → Set (Set.Iio ω₁) := fun m ↦ {α : Set.Iio ω₁ | N_of α = m.down}
  have hunion : (⋃ m : ULift.{1} ℕ, fiber m) = Set.univ := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⟨N_of α⟩, rfl⟩
  have hex_m : ∃ m : ULift.{1} ℕ, Cardinal.aleph 1 ≤ #(fiber m) := by
    by_contra hno
    push Not at hno
    have hle_aleph0 : ∀ m : ULift.{1} ℕ, #(fiber m) ≤ Cardinal.aleph0 := fun m ↦
      Cardinal.lt_aleph_one_iff.mp (hno m)
    have huniv_card : #(Set.univ : Set (Set.Iio ω₁)) = Cardinal.aleph 1 := by
      simp [Ordinal.cardinalMk_Iio]
    have hsum : #(⋃ m : ULift.{1} ℕ, fiber m) ≤ Cardinal.aleph0 := by
      calc #(⋃ m : ULift.{1} ℕ, fiber m) ≤ Cardinal.sum fun m : ULift.{1} ℕ ↦ #(fiber m) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : ULift.{1} ℕ ↦ (Cardinal.aleph0 : Cardinal.{1}) :=
            Cardinal.sum_le_sum _ _ hle_aleph0
        _ = Cardinal.aleph0 * Cardinal.aleph0 := by simp
        _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0
    rw [hunion, huniv_card] at hsum
    exact not_lt_of_ge hsum Cardinal.aleph0_lt_aleph_one
  obtain ⟨m, hm_card⟩ := hex_m
  let A : Set Ordinal.{0} := Subtype.val '' fiber m
  have hA₁ : A ⊆ Set.Iio ω₁ := by
    rintro _ ⟨α, _, rfl⟩
    exact α.2
  have hA_card : #A = Cardinal.aleph 1 := by
    refine le_antisymm ?_ ?_
    · calc #A ≤ #(Set.Iio ω₁) := Cardinal.mk_le_mk_of_subset hA₁
        _ = Cardinal.aleph 1 := by simp [Ordinal.cardinalMk_Iio]
    · rwa [Cardinal.mk_image_eq Subtype.val_injective]
  let g : ℕ → ℕ := fun n ↦ max (g₀ (m.down + 1)) (g₀ n)
  have hg_mono : Monotone g := fun a b hab ↦
    max_le_max le_rfl (hg₀_mono hab)
  refine ⟨A, g, hA₁, hA_card, hg_mono, ?_⟩
  rintro _ ⟨α, hα_fib, rfl⟩ n
  have hN_eq : N_of α = m.down := hα_fib
  by_cases hn : m.down < n
  · exact ((hN_spec α n (hN_eq ▸ hn)).le).trans (le_max_right _ _)
  · have hle_m1 : intervalUpperBound sys n α.1 ≤ intervalUpperBound sys (m.down + 1) α.1 :=
      monotone_intervalUpperBound sys α.2 (by omega)
    have hlt_g0 : intervalUpperBound sys (m.down + 1) α.1 < g₀ (m.down + 1) :=
      hN_spec α (m.down + 1) (by omega)
    exact (hle_m1.trans hlt_g0.le).trans (le_max_left _ _)

/-- Definition 6.4 (`\label{S_omega1}`, `main.tex:463-466`): given a defining set `A ⊆ Iio ω₁`,
`S_{ω₁} = ⋃ α ∈ A, S_α`. -/
noncomputable def schreierOmega1 (sys : ApproxSystem) (A : Set Ordinal.{0}) : Set (Finset ℕ) :=
  ⋃ α ∈ A, SchreierFamily sys α

theorem schreierOmega1_def (sys : ApproxSystem) (A : Set Ordinal.{0}) :
    schreierOmega1 sys A = ⋃ α ∈ A, SchreierFamily sys α := by rw [schreierOmega1]

@[simp, grind =]
theorem mem_schreierOmega1_iff {sys : ApproxSystem} {A : Set Ordinal.{0}} {E : Finset ℕ} :
    E ∈ schreierOmega1 sys A ↔ ∃ α ∈ A, E ∈ SchreierFamily sys α := by
  simp [schreierOmega1]

/-- `S_{ω₁}` is hereditary (`main.tex:467`). -/
theorem isHereditaryFamily_schreierOmega1 (sys : ApproxSystem) (A : Set Ordinal.{0}) :
    IsHereditaryFamily (schreierOmega1 sys A) := by
  rw [isHereditaryFamily_iff]
  intro B E hE hBE
  rw [mem_schreierOmega1_iff] at hE ⊢
  obtain ⟨α, hαA, hEα⟩ := hE
  exact ⟨α, hαA, (isHereditaryFamily_iff.mp (isHereditaryFamily_schreierFamily sys α)) hEα hBE⟩

/-- Lemma 6.6 (`main.tex:476-486`): if `A ⊆ Iio ω₁` is nonempty and `g : ℕ → ℕ` bounds
`G(n, α)` on `A` (`G(n, α) ≤ g(n)` for all `α ∈ A` and `n : ℕ`), then for every `n : ℕ`,
`n ≤ g(n) + 1` and `{n, n + 1, ..., g(n) + 1} ∉ S_{ω₁}`. -/
theorem exists_Icc_notMem_schreierOmega1 (sys : ApproxSystem) {A : Set Ordinal.{0}}
    (hA₁ : A ⊆ Set.Iio ω₁) (hAne : A.Nonempty) {g : ℕ → ℕ}
    (hbnd : ∀ α ∈ A, ∀ n : ℕ, intervalUpperBound sys n α ≤ g n) (n : ℕ) :
    n ≤ g n + 1 ∧ Finset.Icc n (g n + 1) ∉ schreierOmega1 sys A := by
  obtain ⟨α₀, hα₀A⟩ := hAne
  have hn_le_g : n ≤ g n :=
    (intervalUpperBound_spec sys (hA₁ hα₀A) n).1.trans (hbnd α₀ hα₀A n)
  refine ⟨Nat.le_succ_of_le hn_le_g, fun hmem ↦ ?_⟩
  rw [mem_schreierOmega1_iff] at hmem
  obtain ⟨α, hαA, hmem_α⟩ := hmem
  obtain ⟨_, _, hnot⟩ := intervalUpperBound_spec sys (hA₁ hαA) n
  have hle_g : intervalUpperBound sys n α + 1 ≤ g n + 1 := Nat.succ_le_succ (hbnd α hαA n)
  have hsub : Finset.Icc n (intervalUpperBound sys n α + 1) ⊆ Finset.Icc n (g n + 1) := by
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  exact hnot ((isHereditaryFamily_iff.mp (isHereditaryFamily_schreierFamily sys α)) hmem_α hsub)

end Papers.arxiv_2510_02783
