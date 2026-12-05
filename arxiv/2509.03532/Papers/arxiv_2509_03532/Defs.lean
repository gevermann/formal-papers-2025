/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, Rajesh
   Hossain, "The Bohr inequality for vector-valued holomorphic functions with lacunary series in
   complex Banach spaces", arXiv:2509.03532, https://arxiv.org/abs/2509.03532. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachHolomorphic.Analyticity
public import PaperLib.Analysis.BanachHolomorphic.Schwarz
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Definitions for `arxiv-2509.03532`

Core paper-specific predicates, functionals, and characteristic equations from Sabir Ahammed,
Molla Basir Ahamed, and Rajesh Hossain, *The Bohr inequality for vector-valued holomorphic
functions with lacunary series in complex Banach spaces* (`arXiv:2509.03532`), built on the
canonical shared carriers `PiLp t (fun _ : Fin n ↦ ℂ)`, `Complex.taylorHomogPoly`,
`Complex.IsBanachSchwarzMap`, and `Complex.HasZeroOrderAt`.

## Main declarations

* `Papers.arxiv_2509_03532.IsBoundedHolomorphic`: holomorphic mappings `B_X → closedBall 0 1`.
* `Papers.arxiv_2509_03532.IsBalancedConstantTerm`: the constant-term condition
  `|f(0)_j| = ‖f(0)‖_∞` for all `j : Fin n` from equation `(2.1)` (`Eq-BS-1.6`).
* `Papers.arxiv_2509_03532.bohrFunctionalN1`, `Papers.arxiv_2509_03532.areaFunctionalS`,
  `Papers.arxiv_2509_03532.bohrFunctionalMN`: the functionals `𝒩_f^1`, `S_z`, and `ℳ_f^N`.
* `Papers.arxiv_2509_03532.xiEq`, `Papers.arxiv_2509_03532.thm22Eq`,
  `Papers.arxiv_2509_03532.weightPolyW`, `Papers.arxiv_2509_03532.thm23M`,
  `Papers.arxiv_2509_03532.thm23CoeffC`, `Papers.arxiv_2509_03532.SatisfiesThm23CoeffCond`,
  `Papers.arxiv_2509_03532.thm24Eq`: weight polynomial and characteristic root equations from
  Section 2.
-/

public section

open Metric Set
open scoped ENNReal

namespace Papers.arxiv_2509_03532

section BanachMappings

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A mapping `f : X → Y` belongs to `ℋ(B_X, closedBall 0 1)` if it is complex-differentiable on
the open unit ball `B_X = Metric.ball 0 1` and maps `B_X` into `Metric.closedBall 0 1`. -/
def IsBoundedHolomorphic (f : X → Y) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (closedBall 0 1)

/-- Definitional expansion of `IsBoundedHolomorphic`. -/
theorem isBoundedHolomorphic_def (f : X → Y) :
    IsBoundedHolomorphic f =
      (DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (closedBall 0 1)) := by
  unfold IsBoundedHolomorphic; rfl

@[simp]
theorem isBoundedHolomorphic_iff {f : X → Y} :
    IsBoundedHolomorphic f ↔
      DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (closedBall 0 1) := by
  unfold IsBoundedHolomorphic; rfl

/-- Holomorphicity on the open unit ball extracted from `IsBoundedHolomorphic`. -/
theorem IsBoundedHolomorphic.differentiableOn {f : X → Y} (hf : IsBoundedHolomorphic f) :
    DifferentiableOn ℂ f (ball 0 1) := hf.1

/-- Norm bound `‖f z‖ ≤ 1` on the open unit ball extracted from `IsBoundedHolomorphic`. -/
theorem IsBoundedHolomorphic.norm_le_one {f : X → Y} (hf : IsBoundedHolomorphic f)
    {z : X} (hz : z ∈ ball 0 1) : ‖f z‖ ≤ 1 := by
  simpa [mem_closedBall_zero_iff] using hf.2 hz

/-- The origin satisfies `‖f 0‖ ≤ 1` for `IsBoundedHolomorphic f`. -/
theorem IsBoundedHolomorphic.norm_zero_le_one {f : X → Y} (hf : IsBoundedHolomorphic f) :
    ‖f 0‖ ≤ 1 :=
  hf.norm_le_one (mem_ball_self zero_lt_one)

end BanachMappings

section SequenceSpaceDefs

/-- Standing constant-term hypothesis of equation `(2.1)` (`Eq-BS-1.6`): every coordinate of
`a = f(0)` satisfies `|a_j| = ‖a‖_∞`. -/
def IsBalancedConstantTerm {t : ℝ≥0∞} {n : ℕ}
    (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)) : Prop :=
  ∀ j : Fin n, ‖f 0 j‖ = ‖f 0‖

/-- Definitional expansion of `IsBalancedConstantTerm`. -/
theorem isBalancedConstantTerm_def {t : ℝ≥0∞} {n : ℕ}
    (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)) :
    IsBalancedConstantTerm f = (∀ j : Fin n, ‖f 0 j‖ = ‖f 0‖) := by
  unfold IsBalancedConstantTerm; rfl

@[simp]
theorem isBalancedConstantTerm_iff {t : ℝ≥0∞} {n : ℕ}
    {f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)} :
    IsBalancedConstantTerm f ↔ ∀ j : Fin n, ‖f 0 j‖ = ‖f 0‖ := by
  unfold IsBalancedConstantTerm; rfl

variable {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ}

/-- The refined Bohr functional `𝒩_f^1(‖z‖_t)` from Section 2.1 (line 556). -/
noncomputable def bohrFunctionalN1
    (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) : ℝ :=
  (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖) +
    (1 / (1 + ‖f 0‖) + ‖z‖ / (1 - ‖z‖)) *
      (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2)

/-- Definitional expansion of `bohrFunctionalN1`. -/
theorem bohrFunctionalN1_def
    (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) :
    bohrFunctionalN1 f z =
      (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖) +
        (1 / (1 + ‖f 0‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2) := by
  unfold bohrFunctionalN1; rfl

/-- The area-type functional `S_z` from equation `(2.3)` (`BS-eq-1.3`, line 574). -/
noncomputable def areaFunctionalS
    (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) : ℝ :=
  ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2

/-- Definitional expansion of `areaFunctionalS`. -/
theorem areaFunctionalS_def
    (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) :
    areaFunctionalS f z =
      ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2 := by
  unfold areaFunctionalS; rfl

/-- The refined Bohr–Rogosinski functional `ℳ_f^N(‖z‖_t)` from Lemma 3.1 (`Lem-2.1`, line 659). -/
noncomputable def bohrFunctionalMN
    (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
    (N : ℕ) (z : PiLp t (fun _ : Fin n ↦ ℂ)) : ℝ :=
  let k := (N - 1) / 2
  (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + N) z‖) +
    (if k = 0 then 0 else
      ∑ s ∈ Finset.Icc 1 k,
        ‖Complex.taylorHomogPoly f s z‖ ^ 2 * (‖z‖ ^ (N - 2 * s) / (1 - ‖z‖))) +
    (1 / (1 + ‖f 0‖) + ‖z‖ / (1 - ‖z‖)) *
      (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + k + 1) z‖ ^ 2)

/-- Definitional expansion of `bohrFunctionalMN`. -/
theorem bohrFunctionalMN_def
    (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
    (N : ℕ) (z : PiLp t (fun _ : Fin n ↦ ℂ)) :
    bohrFunctionalMN f N z =
      (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + N) z‖) +
        (if (N - 1) / 2 = 0 then 0 else
          ∑ s ∈ Finset.Icc 1 ((N - 1) / 2),
            ‖Complex.taylorHomogPoly f s z‖ ^ 2 * (‖z‖ ^ (N - 2 * s) / (1 - ‖z‖))) +
        (1 / (1 + ‖f 0‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + (N - 1) / 2 + 1) z‖ ^ 2) := by
  unfold bohrFunctionalMN; rfl

/-- For `N = 1`, `bohrFunctionalMN f 1 z` equals `bohrFunctionalN1 f z`. -/
@[simp]
theorem bohrFunctionalMN_one
    (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) :
    bohrFunctionalMN f 1 z = bohrFunctionalN1 f z := by
  simp [bohrFunctionalMN_def, bohrFunctionalN1_def]

end SequenceSpaceDefs

section Equations

/-- Characteristic function `Ξ(r)` of Theorem 2.1 (`Thm-4.1`, equation `(2.2)` / `Eq-4.1`). -/
noncomputable def xiEq (p : ℝ) (m q m₁ m₂ : ℕ) (μ ν r : ℝ) : ℝ :=
  2 * μ * (r ^ (q + m) / (1 - r ^ q)) + 2 * ν * (r ^ m₂ / (1 - r ^ m₂)) -
    p * ((1 - r ^ m₁) / (1 + r ^ m₁))

/-- Definitional expansion of `xiEq`. -/
theorem xiEq_def (p : ℝ) (m q m₁ m₂ : ℕ) (μ ν r : ℝ) :
    xiEq p m q m₁ m₂ μ ν r =
      2 * μ * (r ^ (q + m) / (1 - r ^ q)) + 2 * ν * (r ^ m₂ / (1 - r ^ m₂)) -
        p * ((1 - r ^ m₁) / (1 + r ^ m₁)) := by
  unfold xiEq; rfl

/-- Characteristic function for `R_2(p)` in Theorem 2.2 (`Thm-1.2`, line 567). -/
noncomputable def thm22Eq (p : ℝ) (m₁ : ℕ) (r : ℝ) : ℝ :=
  r / (1 - r) + r ^ m₁ / (1 - r ^ m₁) - p / 2

/-- Definitional expansion of `thm22Eq`. -/
theorem thm22Eq_def (p : ℝ) (m₁ : ℕ) (r : ℝ) :
    thm22Eq p m₁ r = r / (1 - r) + r ^ m₁ / (1 - r ^ m₁) - p / 2 := by
  unfold thm22Eq; rfl

/-- Weight polynomial `W_N(x) = ∑_{i=1}^N d_i x^i` from Theorem 2.3 (`BS-eq-2.77`, line 578). -/
noncomputable def weightPolyW (N : ℕ) (d : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, d i * x ^ (i.val + 1)

/-- Definitional expansion of `weightPolyW`. -/
theorem weightPolyW_def (N : ℕ) (d : Fin N → ℝ) (x : ℝ) :
    weightPolyW N d x = ∑ i : Fin N, d i * x ^ (i.val + 1) := by
  unfold weightPolyW; rfl

/-- The constant `M_p = p (2 + p) / (4 p + 4)` from Theorem 2.3 (`Thm-2.1`, line 592). -/
noncomputable def thm23M (p : ℝ) : ℝ := p * (2 + p) / (4 * p + 4)

/-- Definitional expansion of `thm23M`. -/
theorem thm23M_def (p : ℝ) : thm23M p = p * (2 + p) / (4 * p + 4) := by
  unfold thm23M; rfl

/-- The extremal constants `c_s = max_{u ∈ [0,1]} u (1 + u)^2 (1 - u^2)^{2s - 2}` from Theorem 2.3
(`Thm-2.1`, line 594). For `s = 1`, `c_1 = 4`, so `2 (2 s - 1) c_s = 8`. -/
noncomputable def thm23CoeffC (s : ℕ) : ℝ :=
  sSup ((fun u : ℝ ↦ u * (1 + u) ^ 2 * (1 - u ^ 2) ^ (2 * s - 2)) '' Icc 0 1)

/-- Definitional expansion of `thm23CoeffC`. -/
theorem thm23CoeffC_def (s : ℕ) :
    thm23CoeffC s =
      sSup ((fun u : ℝ ↦ u * (1 + u) ^ 2 * (1 - u ^ 2) ^ (2 * s - 2)) '' Icc 0 1) := by
  unfold thm23CoeffC; rfl

/-- The coefficient condition `(2.5)` (`eq-2.2`, line 590) of Theorem 2.3 (`Thm-2.1`). -/
def SatisfiesThm23CoeffCond (p : ℝ) (N : ℕ) (d : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 ≤ d i) ∧
    (∑ i : Fin N,
      (2 * (2 * (i.val + 1) - 1) : ℝ) * thm23CoeffC (i.val + 1) * d i *
        (thm23M p) ^ (2 * (i.val + 1))) ≤ p

/-- Definitional expansion of `SatisfiesThm23CoeffCond`. -/
theorem satisfiesThm23CoeffCond_def (p : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    SatisfiesThm23CoeffCond p N d =
      ((∀ i : Fin N, 0 ≤ d i) ∧
        (∑ i : Fin N,
          (2 * (2 * (i.val + 1) - 1) : ℝ) * thm23CoeffC (i.val + 1) * d i *
            (thm23M p) ^ (2 * (i.val + 1))) ≤ p) := by
  unfold SatisfiesThm23CoeffCond; rfl

/-- Characteristic function for `R^p_{m_1, N}` in Theorem 2.4 (`Thm-1.4`, equation `BS-Eq-1.11`). -/
noncomputable def thm24Eq (p : ℝ) (m₁ N : ℕ) (r : ℝ) : ℝ :=
  p * ((1 - r ^ m₁) / (1 + r ^ m₁)) - 2 * r ^ N / (1 - r)

/-- Definitional expansion of `thm24Eq`. -/
theorem thm24Eq_def (p : ℝ) (m₁ N : ℕ) (r : ℝ) :
    thm24Eq p m₁ N r = p * ((1 - r ^ m₁) / (1 + r ^ m₁)) - 2 * r ^ N / (1 - r) := by
  unfold thm24Eq; rfl

end Equations

end Papers.arxiv_2509_03532
