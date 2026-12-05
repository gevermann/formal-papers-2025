module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2509_12943.InvariantCurves.PoincareModels

import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Even-Period Loop-Doubling Parity and Abstract Circle-Pair Model

Formalization of the loop-doubling iterate parity law (`isLoopDoubledPair_iterate_parity`), the
printed Section 3.3 even-period claim (`PrintedEvenPeriodClaim`), and the abstract topological
counterexample `evenCycleCircleModel p` on `UnitAddCircle × Fin 2`.

For any loop-doubled pair `(Γ₀, Γ₁)` of `f` and `x₀ ∈ Γ₀`, `(f^[k]) x₀` belongs to `Γ₀` iff `k` is
even and to `Γ₁` iff `k` is odd (`isLoopDoubledPair_iterate_parity`). Thus for even `p`, `(f^[p])`
maps `Γ₀` to itself rather than swapping `Γ₀` and `Γ₁`, but `(f^[p]) x₀` can shift by half a turn
along `Γ₀` instead of fixing `x₀`, as witnessed on `UnitAddCircle × Fin 2` by
`evenCycleCircleModel_iterate_p_ne_self`.

## Main declarations

* `isLoopDoubledPair_iterate_parity`: `(f^[k]) x₀ ∈ Γ₀ ↔ Even k` and `(f^[k]) x₀ ∈ Γ₁ ↔ Odd k`.
* `PrintedEvenPeriodClaim`, `printedEvenPeriodClaim_def`, `printedEvenPeriodClaim_iff`.
* `evenCycleCircleModel`, `evenCycleCircleModel_def`, `evenCycleCircleModel_apply`,
  `evenCycleCircleModel_symm_apply`, `evenCycleCircleModel_iterate`.
* `coe_unitAddCircle_ne_zero_of_Ioo`, `evenCycleCircleModel_minimalPeriod`,
  `evenCycleCircleModel_iterate_two_minimalPeriod`, `evenCycleCircleModel_iterate_p_ne_self`,
  `evenCycleCircleModel_swaps_sheets`.

## Source correspondence

- Specification: `main.tex`, Section 3.3 (`lines 372–385`).
-/

public section

namespace Papers.arxiv_2509_12943

open Dynamics Function Set Topology

/-- For any loop-doubled pair `(Γ₀, Γ₁)` of `f` and any point `x₀ ∈ Γ₀`, the iterates `(f^[k]) x₀`
alternate strictly between `Γ₀` at even steps and `Γ₁` at odd steps. In particular, for even `p`,
`(f^[p]) x₀ ∈ Γ₀`, preserving `Γ₀` setwise without forcing `(f^[p]) x₀ = x₀`. -/
theorem isLoopDoubledPair_iterate_parity {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {Γ₀ Γ₁ : Set (Fin 3 → ℝ)} (h : IsLoopDoubledPair f Γ₀ Γ₁) {x₀ : Fin 3 → ℝ}
    (hx₀ : x₀ ∈ Γ₀) (k : ℕ) :
    ((f^[k]) x₀ ∈ Γ₀ ↔ Even k) ∧ ((f^[k]) x₀ ∈ Γ₁ ↔ Odd k) := by
  obtain ⟨hdisj, _, _, h01, h10⟩ := (isLoopDoubledPair_iff f Γ₀ Γ₁).mp h
  have hmem : (Even k → (f^[k]) x₀ ∈ Γ₀) ∧ (Odd k → (f^[k]) x₀ ∈ Γ₁) := by
    induction k with
    | zero => exact ⟨fun _ ↦ hx₀, fun hodd ↦ absurd hodd (by decide)⟩
    | succ k ih =>
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · have hk : Odd k := by simpa [Nat.even_add_one, Nat.not_even_iff_odd] using hev
        rw [iterate_succ_apply', ← h10]
        exact mem_image_of_mem f (ih.2 hk)
      · have hk : Even k := by
          rw [← Nat.not_even_iff_odd, Nat.even_add_one, not_not] at hodd
          exact hodd
        rw [iterate_succ_apply', ← h01]
        exact mem_image_of_mem f (ih.1 hk)
  refine ⟨⟨fun h0 ↦ ?_, hmem.1⟩, ⟨fun h1 ↦ ?_, hmem.2⟩⟩
  · by_contra hne
    exact disjoint_left.mp hdisj h0 (hmem.2 (Nat.not_even_iff_odd.mp hne))
  · by_contra hno
    exact disjoint_left.mp hdisj (hmem.1 (Nat.not_odd_iff_even.mp hno)) h1

/-- Printed even-period claim asserting that no global $C^\infty$ 3D diffeomorphism `f` with a
loop-doubled pair supports an attracting `2 * p`-cycle (`Even p`, `2 ≤ p`) jumping between `Γ₀`
and `Γ₁` without `(f^[p]) x₀ = x₀`. -/
def PrintedEvenPeriodClaim : Prop :=
  ∀ (p : ℕ), Even p → 2 ≤ p →
    ∀ (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (Γ₀ Γ₁ : Set (Fin 3 → ℝ)) (x₀ : Fin 3 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → Function.Bijective f →
      (∃ g : (Fin 3 → ℝ) → Fin 3 → ℝ,
        Function.LeftInverse g f ∧ Function.RightInverse g f ∧ ContDiff ℝ (⊤ : ℕ∞) g) →
      IsLoopDoubledPair f Γ₀ Γ₁ → x₀ ∈ Γ₀ → IsDiscreteAttractingPt (f^[2 * p]) x₀ →
      minimalPeriod f x₀ = 2 * p → minimalPeriod (f^[2]) x₀ = p → (f^[p]) x₀ = x₀

/-- Definitional unfolding of `PrintedEvenPeriodClaim`. -/
lemma printedEvenPeriodClaim_def : PrintedEvenPeriodClaim =
    (∀ (p : ℕ), Even p → 2 ≤ p →
      ∀ (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (Γ₀ Γ₁ : Set (Fin 3 → ℝ)) (x₀ : Fin 3 → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f → Function.Bijective f →
        (∃ g : (Fin 3 → ℝ) → Fin 3 → ℝ,
          Function.LeftInverse g f ∧ Function.RightInverse g f ∧ ContDiff ℝ (⊤ : ℕ∞) g) →
        IsLoopDoubledPair f Γ₀ Γ₁ → x₀ ∈ Γ₀ → IsDiscreteAttractingPt (f^[2 * p]) x₀ →
        minimalPeriod f x₀ = 2 * p → minimalPeriod (f^[2]) x₀ = p → (f^[p]) x₀ = x₀) := by rfl

/-- Characterization of `PrintedEvenPeriodClaim`. -/
@[simp, grind =] lemma printedEvenPeriodClaim_iff : PrintedEvenPeriodClaim ↔
    ∀ (p : ℕ), Even p → 2 ≤ p →
      ∀ (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (Γ₀ Γ₁ : Set (Fin 3 → ℝ)) (x₀ : Fin 3 → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f → Function.Bijective f →
        (∃ g : (Fin 3 → ℝ) → Fin 3 → ℝ,
          Function.LeftInverse g f ∧ Function.RightInverse g f ∧ ContDiff ℝ (⊤ : ℕ∞) g) →
        IsLoopDoubledPair f Γ₀ Γ₁ → x₀ ∈ Γ₀ → IsDiscreteAttractingPt (f^[2 * p]) x₀ →
        minimalPeriod f x₀ = 2 * p → minimalPeriod (f^[2]) x₀ = p → (f^[p]) x₀ = x₀ := by rfl

/-- Abstract circle-pair counterexample homeomorphism on `UnitAddCircle × Fin 2` for any `p : ℕ`,
advancing the angle by `1 / (2 * p)` and swapping the two circle sheets. -/
noncomputable def evenCycleCircleModel (p : ℕ) :
    (UnitAddCircle × Fin 2) ≃ₜ (UnitAddCircle × Fin 2) where
  toFun q := (q.1 + ↑(1 / (2 * p : ℝ)), 1 - q.2)
  invFun q := (q.1 - ↑(1 / (2 * p : ℝ)), 1 - q.2)
  left_inv := fun ⟨_, s⟩ ↦ Prod.ext (add_sub_cancel_right _ _)
    (by dsimp only; fin_cases s <;> rfl)
  right_inv := fun ⟨_, s⟩ ↦ Prod.ext (sub_add_cancel _ _)
    (by dsimp only; fin_cases s <;> rfl)
  continuous_toFun := (continuous_fst.add continuous_const).prodMk
    (continuous_of_discreteTopology.comp continuous_snd)
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk
    (continuous_of_discreteTopology.comp continuous_snd)

/-- Unapplied function-valued unfolding of `evenCycleCircleModel`. -/
lemma evenCycleCircleModel_def (p : ℕ) :
    (evenCycleCircleModel p : UnitAddCircle × Fin 2 → UnitAddCircle × Fin 2) =
      fun q ↦ (q.1 + ((1 / (2 * p : ℝ) : ℝ) : UnitAddCircle), 1 - q.2) := by rfl

/-- Pointwise evaluation of `evenCycleCircleModel`. -/
@[simp, grind =] lemma evenCycleCircleModel_apply (p : ℕ) (θ : UnitAddCircle) (s : Fin 2) :
    evenCycleCircleModel p (θ, s) = (θ + ↑(1 / (2 * p : ℝ)), 1 - s) := by rfl

/-- Pointwise evaluation of `(evenCycleCircleModel p).symm`. -/
@[simp, grind =] lemma evenCycleCircleModel_symm_apply (p : ℕ) (θ : UnitAddCircle) (s : Fin 2) :
    (evenCycleCircleModel p).symm (θ, s) = (θ - ↑(1 / (2 * p : ℝ)), 1 - s) := by rfl

/-- Explicit `k`-step iterate formula for `evenCycleCircleModel p`. -/
theorem evenCycleCircleModel_iterate (p k : ℕ) (θ : UnitAddCircle) (s : Fin 2) :
    (evenCycleCircleModel p)^[k] (θ, s) =
      (θ + ↑((k : ℝ) / (2 * p : ℝ)), if Even k then s else 1 - s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, evenCycleCircleModel_apply]
    refine Prod.ext (by
        rw [add_assoc, ← AddCircle.coe_add]
        exact congrArg (fun x : ℝ ↦ θ + (x : UnitAddCircle)) (by push_cast; ring))
      (by
        by_cases hk : Even k
        · simp [hk, show ¬ Even (k + 1) by simpa [Nat.even_add_one] using hk]
        · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
          fin_cases s <;> simp [hk, hk1])

/-- No real number strictly between `0` and `1` projects to `0` in `UnitAddCircle`. -/
theorem coe_unitAddCircle_ne_zero_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x : UnitAddCircle) ≠ 0 := fun h ↦ by
  rw [← AddCircle.coe_zero (1 : ℝ)] at h
  linarith [(AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hx0.le, by linarith⟩ ⟨le_rfl, by norm_num⟩).mp h]

/-- For every `p ≥ 2`, `(θ, s)` under `evenCycleCircleModel p` has minimal period `2 * p`. -/
theorem evenCycleCircleModel_minimalPeriod {p : ℕ} (hp2 : 2 ≤ p)
    (θ : UnitAddCircle) (s : Fin 2) : minimalPeriod (evenCycleCircleModel p) (θ, s) = 2 * p := by
  have h2p_pos : 0 < 2 * p := by omega
  have hper : IsPeriodicPt (evenCycleCircleModel p) (2 * p) (θ, s) := by
    rw [IsPeriodicPt, IsFixedPt, evenCycleCircleModel_iterate,
      ite_eq_left_iff.mpr (absurd (even_two_mul p)),
      show ((2 * p : ℕ) : ℝ) / (2 * p : ℝ) = 1 by push_cast; exact div_self (by positivity),
      AddCircle.coe_period, add_zero]
  refine (hper.minimalPeriod_le h2p_pos).antisymm (not_lt.mp fun hlt ↦ ?_)
  have hm_pos := hper.minimalPeriod_pos h2p_pos
  have hm_fix := isPeriodicPt_minimalPeriod (evenCycleCircleModel p) (θ, s)
  rw [IsPeriodicPt, IsFixedPt, evenCycleCircleModel_iterate] at hm_fix
  have hfst := congrArg Prod.fst hm_fix; dsimp only at hfst; rw [add_eq_left] at hfst
  exact coe_unitAddCircle_ne_zero_of_Ioo (by positivity)
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)) hfst

/-- For every `p ≥ 2`, `(evenCycleCircleModel p)^[2]` has minimal period `p`. -/
theorem evenCycleCircleModel_iterate_two_minimalPeriod {p : ℕ} (hp2 : 2 ≤ p)
    (θ : UnitAddCircle) (s : Fin 2) : minimalPeriod ((evenCycleCircleModel p)^[2]) (θ, s) = p := by
  rw [minimalPeriod_iterate_eq_div_gcd (by norm_num), evenCycleCircleModel_minimalPeriod hp2,
    show Nat.gcd (2 * p) 2 = 2 from by rw [Nat.gcd_comm]; exact Nat.gcd_eq_left ⟨p, rfl⟩,
    Nat.mul_div_right p (by norm_num)]

/-- After `p` steps (`Even p`, `2 ≤ p`), `evenCycleCircleModel p` returns to sheet `0` at
`θ + 1/2 ≠ θ`. -/
theorem evenCycleCircleModel_iterate_p_ne_self {p : ℕ} (hp : Even p) (hp2 : 2 ≤ p)
    (θ : UnitAddCircle) : ((evenCycleCircleModel p)^[p] (θ, 0) = (θ + ↑(1 / 2 : ℝ), 0)) ∧
      (evenCycleCircleModel p)^[p] (θ, 0) ≠ (θ, 0) := by
  have hp_pos : 0 < p := by omega
  have heq : (evenCycleCircleModel p)^[p] (θ, 0) = (θ + ↑(1 / 2 : ℝ), 0) := by
    rw [evenCycleCircleModel_iterate, ite_eq_left_iff.mpr (absurd hp)]; congr 2
    rw [show (p : ℝ) / (2 * p : ℝ) = 1 / 2 by field_simp [(by positivity : (p : ℝ) ≠ 0)]]
  refine ⟨heq, fun h ↦ ?_⟩; rw [heq] at h
  have hfst := congrArg Prod.fst h; dsimp only at hfst; rw [add_eq_left] at hfst
  exact coe_unitAddCircle_ne_zero_of_Ioo (by norm_num) (by norm_num) hfst

/-- `evenCycleCircleModel p` swaps `UnitAddCircle × {0}` and `UnitAddCircle × {1}`. -/
theorem evenCycleCircleModel_swaps_sheets (p : ℕ) :
    evenCycleCircleModel p '' (Set.univ ×ˢ ({0} : Set (Fin 2))) = Set.univ ×ˢ ({1} : Set (Fin 2)) ∧
      evenCycleCircleModel p '' (Set.univ ×ˢ ({1} : Set (Fin 2))) =
        Set.univ ×ˢ ({0} : Set (Fin 2)) := by
  constructor <;> ext ⟨θ, s⟩ <;> simp only [mem_image, mem_prod, mem_univ, mem_singleton_iff,
    true_and, Prod.exists]
  · exact ⟨fun ⟨_, _, rfl, h⟩ ↦ by simpa [evenCycleCircleModel_apply] using
      (congrArg Prod.snd h).symm, fun h ↦ ⟨θ - ↑(1 / (2 * p : ℝ)), 0, rfl, by
        subst h; simp [evenCycleCircleModel_apply]⟩⟩
  · exact ⟨fun ⟨_, _, rfl, h⟩ ↦ by simpa [evenCycleCircleModel_apply] using
      (congrArg Prod.snd h).symm, fun h ↦ ⟨θ - ↑(1 / (2 * p : ℝ)), 1, rfl, by
        subst h; simp [evenCycleCircleModel_apply]⟩⟩

end Papers.arxiv_2509_12943
