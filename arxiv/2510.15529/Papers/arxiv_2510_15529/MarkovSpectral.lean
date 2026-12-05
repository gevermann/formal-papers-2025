module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.MarkovChain.Mixing
public import CslibFrontier.Probability.MarkovChain.Spectral
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov Chains, Spectral Gaps, Conductance, Congestion, and Classical Walk Search

This module formalizes Appendix A.1 (`main.tex:732-845`) and the classical random-walk search
algorithm (Section 3.4, Algorithm 1 `code:c_search` and Theorem `thm:c_search`,
`main.tex:309-332`) of `arXiv:2510.15529`, built directly on `Cslib.Probability.MarkovChain`
(`Basic`, `Mixing`, `Spectral`).

## Main definitions

* `Papers.arxiv_2510_15529.IsLazy`, `Papers.arxiv_2510_15529.IsIrreducible`: laziness
  (`P x x ≥ 1 / 2`) and irreducibility of a discrete Markov chain (`main.tex:751, 775`).
* `Papers.arxiv_2510_15529.SatisfiesKolmogorov`: Kolmogorov's closed-loop reversibility
  condition (`main.tex:768-771`).
* `Papers.arxiv_2510_15529.ergodicFlow`, `Papers.arxiv_2510_15529.piMass`,
  `Papers.arxiv_2510_15529.bottleneckRatio`, `Papers.arxiv_2510_15529.conductance`:
  ergodic flow `Q(S, T)`, subset mass `π(S)`, bottleneck ratio `Φ(S)`, and conductance `Φ`
  (`main.tex:795-804`).
* `Papers.arxiv_2510_15529.CanonicalPaths`, `Papers.arxiv_2510_15529.congestion`:
  canonical path families `Γ` and edge congestion `ρ(Γ)` (`main.tex:815-825`).
* `Papers.arxiv_2510_15529.classicalSearchMissProb`: miss probability of Algorithm 1
  (`code:c_search`, `main.tex:318-332`).

## Main results

* `Papers.arxiv_2510_15529.kolmogorov_criterion`: Kolmogorov's Criterion (`thm:kolmogorov`,
  `main.tex:766-774`).
* `Papers.arxiv_2510_15529.mixingTime_bounds`: Levin–Peres mixing-time lower and upper bounds
  (`main.tex:781-790`), derived from `Cslib.Probability.MarkovChain.Spectral`.
* `Papers.arxiv_2510_15529.cheeger_inequality`: Alon–Milman Cheeger inequality
  `Φ² / 2 ≤ δ(P) ≤ 2 Φ` (`thm:conductance`, `main.tex:807-812`).
* `Papers.arxiv_2510_15529.conductance_ge_inv_two_congestion`: `Φ ≥ 1 / (2 ρ(Γ))`
  (`thm:congestion`, `main.tex:830-836`).
* `Papers.arxiv_2510_15529.spectralGap_ge_inv_eight_congestion_sq`: `δ(P) ≥ 1 / (8 ρ(Γ)²)`
  (`thm:eigenvalue_gap`, `main.tex:840-845`).
* `Papers.arxiv_2510_15529.classical_search_via_random_walk`: Classical Search via Random
  Walk (`thm:c_search`, `main.tex:309-317`).
-/

public section

namespace Papers.arxiv_2510_15529

open Cslib.Probability Cslib.Probability.MarkovChain Finset
open scoped ENNReal

section LazinessAndIrreducibility

variable {Ω : Type*}

/-- A Markov chain `P` is *lazy* if the holding probability at every state is at least `1 / 2`
(`main.tex:775`). -/
def IsLazy (P : MarkovChain Ω) : Prop :=
  ∀ x : Ω, (2⁻¹ : ℝ≥0∞) ≤ P x x

/-- Characterization of `IsLazy`. -/
theorem isLazy_iff {P : MarkovChain Ω} : IsLazy P ↔ ∀ x : Ω, (2⁻¹ : ℝ≥0∞) ≤ P x x :=
  Iff.rfl

/-- `P.lazy` is always lazy. -/
theorem isLazy_lazy (P : MarkovChain Ω) : IsLazy P.lazy := by
  intro x
  rw [MarkovChain.lazy_apply_self]
  exact le_add_self

/-- Any lazy Markov chain `P` (with `P x x ≥ 1 / 2`) equals `Q.lazy` for a Markov chain `Q`. -/
theorem IsLazy.exists_lazy_eq {P : MarkovChain Ω} (hlazy : IsLazy P) :
    ∃ Q : MarkovChain Ω, P = Q.lazy := by
  classical
  let qFun : Ω → Ω → ℝ≥0∞ := fun x y =>
    if y = x then 2 * P x x - 1 else 2 * P x y
  have h2ge1 : ∀ x, (1 : ℝ≥0∞) ≤ 2 * P x x := fun x =>
    calc (1 : ℝ≥0∞) = 2 * (2⁻¹ : ℝ≥0∞) := by
          rw [ENNReal.mul_inv_cancel (by simp) (by simp)]
      _ ≤ 2 * P x x := mul_le_mul_right (hlazy x) 2
  have hsum : ∀ x, HasSum (qFun x) 1 := by
    intro x
    have hPsum : ∑' y, P x y = 1 := (P x).tsum_coe
    have hsplit : ∑' y, qFun x y + 1 = 2 * ∑' y, P x y := by
      have hterm : ∀ y, qFun x y + (if y = x then (1 : ℝ≥0∞) else 0) = 2 * P x y := by
        intro y
        by_cases hy : y = x
        · subst hy; simp only [qFun, ↓reduceIte]; exact tsub_add_cancel_of_le (h2ge1 y)
        · simp [qFun, hy]
      calc ∑' y, qFun x y + 1
          = ∑' y, qFun x y + ∑' y, (if y = x then (1 : ℝ≥0∞) else 0) := by simp [tsum_ite_eq]
        _ = ∑' y, (qFun x y + if y = x then (1 : ℝ≥0∞) else 0) := tsum_add.symm
        _ = ∑' y, 2 * P x y := tsum_congr hterm
        _ = 2 * ∑' y, P x y := ENNReal.tsum_mul_left
    rw [hPsum, mul_one, show (2 : ℝ≥0∞) = 1 + 1 by norm_num, add_comm] at hsplit
    have htsum_eq : ∑' y, qFun x y = 1 :=
      (ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp hsplit
    exact htsum_eq ▸ (CompleteLattice.summable (f := qFun x)).hasSum
  refine ⟨⟨fun x => ⟨qFun x, hsum x⟩⟩, ?_⟩
  ext x y
  rw [MarkovChain.lazy_apply]
  change P x y = 2⁻¹ * qFun x y + if y = x then 2⁻¹ else 0
  rcases eq_or_ne y x with rfl | hy
  · simp only [qFun, ↓reduceIte]
    rw [ENNReal.mul_sub (fun _ _ => by simp), mul_one, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul, tsub_add_cancel_of_le (hlazy y)]
  · simp only [qFun, hy, ↓reduceIte, add_zero]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- For a lazy reversible Markov chain `P` on a nontrivial finite state space with strictly
positive `π`, the absolute spectral gap equals the spectral gap `δ(P) = 1 - λ₂`
(`main.tex:775-778`). -/
theorem IsLazy.absSpectralGap_eq_spectralGap [Fintype Ω] [Nontrivial Ω] {P : MarkovChain Ω}
    {π : PMF Ω} (hlazy : IsLazy P) (hrev : P.IsReversible π) (hπ : ∀ x, π x ≠ 0) :
    P.absSpectralGap π = P.spectralGap π := by
  classical
  obtain ⟨Q, rfl⟩ := hlazy.exists_lazy_eq
  have hQrev : Q.IsReversible π := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · have h := hrev x y
      rw [MarkovChain.lazy_apply_of_ne Q hxy, MarkovChain.lazy_apply_of_ne Q hxy.symm] at h
      have h' : (2⁻¹ : ℝ≥0∞) * (π x * Q x y) = (2⁻¹ : ℝ≥0∞) * (π y * Q y x) := by
        calc (2⁻¹ : ℝ≥0∞) * (π x * Q x y) = π x * (2⁻¹ * Q x y) := by ring
          _ = π y * (2⁻¹ * Q y x) := h
          _ = (2⁻¹ : ℝ≥0∞) * (π y * Q y x) := by ring
      exact (ENNReal.mul_right_inj (by simp : (2⁻¹ : ℝ≥0∞) ≠ 0) (by simp)).mp h'
  rw [hQrev.absSpectralGap_lazy hπ, Q.spectralGap_lazy π]

/-- Transition probability product along a sequence of states `x₀ :: l` ending at `y`:
`P(x₀, l₀) * P(l₀, l₁) * ... * P(l_{m-1}, y)`. -/
noncomputable def pathProd (P : MarkovChain Ω) : Ω → List Ω → Ω → ℝ≥0∞
  | x, [], y => P x y
  | x, z :: l, y => P x z * pathProd P z l y

/-- Reverse transition probability product along `x₀ :: l` ending at `y`:
`P(y, l_{m-1}) * ... * P(l₀, x₀)`. -/
noncomputable def revPathProd (P : MarkovChain Ω) : Ω → List Ω → Ω → ℝ≥0∞
  | x, [], y => P y x
  | x, z :: l, y => revPathProd P z l y * P z x

/-- Empty-list evaluation of `pathProd`. -/
theorem pathProd_nil (P : MarkovChain Ω) (x y : Ω) : pathProd P x [] y = P x y := by rfl

/-- Cons evaluation of `pathProd`. -/
theorem pathProd_cons (P : MarkovChain Ω) (x z y : Ω) (l : List Ω) :
    pathProd P x (z :: l) y = P x z * pathProd P z l y := by rfl

/-- Path product splits across list concatenation. -/
theorem pathProd_append (P : MarkovChain Ω) (x y z : Ω) (l₁ l₂ : List Ω) :
    pathProd P x (l₁ ++ y :: l₂) z = pathProd P x l₁ y * pathProd P y l₂ z := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append, pathProd, ih, mul_assoc]

/-- Reverse path product splits across list concatenation. -/
theorem revPathProd_append (P : MarkovChain Ω) (x y z : Ω) (l₁ l₂ : List Ω) :
    revPathProd P x (l₁ ++ y :: l₂) z = revPathProd P y l₂ z * revPathProd P x l₁ y := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append, revPathProd, ih, mul_assoc]

/-- Reverse path product equals forward path product along the reversed intermediate list. -/
theorem revPathProd_eq_pathProd_reverse (P : MarkovChain Ω) (x y : Ω) (l : List Ω) :
    revPathProd P x l y = pathProd P y l.reverse x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [revPathProd, List.reverse_cons, ih]
    have h := pathProd_append P y a x l.reverse []
    simpa [pathProd] using h.symm

/-- A Markov chain `P` is *irreducible* if every state is reachable from every other state by a
finite positive-probability path (`main.tex:751`). -/
def IsIrreducible (P : MarkovChain Ω) : Prop :=
  ∀ x y : Ω, ∃ l : List Ω, 0 < pathProd P x l y

/-- Characterization of `IsIrreducible`. -/
theorem isIrreducible_iff {P : MarkovChain Ω} :
    IsIrreducible P ↔ ∀ x y : Ω, ∃ l : List Ω, 0 < pathProd P x l y :=
  Iff.rfl

/-- Kolmogorov's closed-loop condition (`main.tex:768-771`): for every base state `x` and finite
intermediate sequence `l`, the forward loop probability product equals the backward loop
probability product. -/
def SatisfiesKolmogorov (P : MarkovChain Ω) : Prop :=
  ∀ (x : Ω) (l : List Ω), pathProd P x l x = revPathProd P x l x

/-- Characterization of `SatisfiesKolmogorov`. -/
theorem satisfiesKolmogorov_iff {P : MarkovChain Ω} :
    SatisfiesKolmogorov P ↔ ∀ (x : Ω) (l : List Ω), pathProd P x l x = revPathProd P x l x :=
  Iff.rfl

/-- Detailed balance along any finite path in a reversible Markov chain. -/
theorem pathProd_mul_pi_eq_revPathProd_mul_pi {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) (x y : Ω) (l : List Ω) :
    π x * pathProd P x l y = π y * revPathProd P x l y := by
  induction l generalizing x with
  | nil => exact hrev x y
  | cons z l ih =>
    simp only [pathProd, revPathProd]
    calc π x * (P x z * pathProd P z l y)
        = (π x * P x z) * pathProd P z l y := by ring
      _ = (π z * P z x) * pathProd P z l y := by rw [hrev x z]
      _ = (π z * pathProd P z l y) * P z x := by ring
      _ = (π y * revPathProd P z l y) * P z x := by rw [ih z]
      _ = π y * (revPathProd P z l y * P z x) := by ring

private theorem pathProd_ne_top (P : MarkovChain Ω) (x y : Ω) (l : List Ω) :
    pathProd P x l y ≠ ⊤ := by
  induction l generalizing x with
  | nil => exact (P x).apply_ne_top y
  | cons z l ih => exact ENNReal.mul_ne_top ((P x).apply_ne_top z) (ih z)

private theorem revPathProd_ne_top (P : MarkovChain Ω) (x y : Ω) (l : List Ω) :
    revPathProd P x l y ≠ ⊤ := by
  rw [revPathProd_eq_pathProd_reverse]
  exact pathProd_ne_top P y x l.reverse

private theorem pos_revPathProd_of_pos_pathProd {P : MarkovChain Ω} (hirr : IsIrreducible P)
    (hkol : SatisfiesKolmogorov P) {x y : Ω} {l : List Ω} (hpos : 0 < pathProd P x l y) :
    0 < revPathProd P x l y := by
  obtain ⟨l', hl'⟩ := hirr y x
  have hloop : pathProd P x (l ++ y :: l') x = revPathProd P x (l ++ y :: l') x :=
    hkol x (l ++ y :: l')
  rw [pathProd_append, revPathProd_append] at hloop
  have hpos_lhs : 0 < pathProd P x l y * pathProd P y l' x :=
    ENNReal.mul_pos hpos.ne' hl'.ne'
  rw [hloop] at hpos_lhs
  by_contra h0
  push Not at h0
  have hzero : revPathProd P x l y = 0 := nonpos_iff_eq_zero.mp h0
  rw [hzero, mul_zero] at hpos_lhs
  exact lt_irrefl 0 hpos_lhs

/-- **Kolmogorov's Criterion** (`thm:kolmogorov`, `main.tex:766-774`): an irreducible finite Markov
chain `P` admits a strictly positive reversible stationary distribution `π` if and only if every
closed loop has equal forward and backward transition probability products. -/
theorem kolmogorov_criterion [Finite Ω] [Nonempty Ω] {P : MarkovChain Ω}
    (hirr : IsIrreducible P) :
    (∃ π : PMF Ω, (∀ x, π x ≠ 0) ∧ P.IsReversible π) ↔ SatisfiesKolmogorov P := by
  constructor
  · rintro ⟨π, hπ, hrev⟩ x l
    have h := pathProd_mul_pi_eq_revPathProd_mul_pi hrev x x l
    exact (ENNReal.mul_right_inj (hπ x) (π.apply_ne_top x)).mp h
  · intro hkol
    classical
    let _ : Fintype Ω := Fintype.ofFinite Ω
    obtain ⟨x₀⟩ := ‹Nonempty Ω›
    have hratio : ∀ (x : Ω) (l₁ l₂ : List Ω),
        0 < pathProd P x₀ l₁ x → 0 < pathProd P x₀ l₂ x →
        (pathProd P x₀ l₁ x).toReal / (revPathProd P x₀ l₁ x).toReal =
          (pathProd P x₀ l₂ x).toReal / (revPathProd P x₀ l₂ x).toReal := by
      intro x l₁ l₂ h₁ h₂
      have hr₁ : 0 < revPathProd P x₀ l₁ x := pos_revPathProd_of_pos_pathProd hirr hkol h₁
      have hr₂ : 0 < revPathProd P x₀ l₂ x := pos_revPathProd_of_pos_pathProd hirr hkol h₂
      have hloop : pathProd P x₀ (l₁ ++ x :: l₂.reverse) x₀ =
          revPathProd P x₀ (l₁ ++ x :: l₂.reverse) x₀ := hkol x₀ _
      rw [pathProd_append, revPathProd_append, ← revPathProd_eq_pathProd_reverse,
        show revPathProd P x l₂.reverse x₀ = pathProd P x₀ l₂ x by
          rw [revPathProd_eq_pathProd_reverse, List.reverse_reverse]] at hloop
      have hreal : (pathProd P x₀ l₁ x).toReal * (revPathProd P x₀ l₂ x).toReal =
          (pathProd P x₀ l₂ x).toReal * (revPathProd P x₀ l₁ x).toReal := by
        have h := congrArg ENNReal.toReal hloop; rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at h
      exact (div_eq_div_iff (ENNReal.toReal_pos hr₁.ne' (revPathProd_ne_top P x₀ x l₁)).ne'
        (ENNReal.toReal_pos hr₂.ne' (revPathProd_ne_top P x₀ x l₂)).ne').mpr hreal
    let w : Ω → ℝ := fun x =>
      let l := (hirr x₀ x).choose
      (pathProd P x₀ l x).toReal / (revPathProd P x₀ l x).toReal
    have hw_eq : ∀ (x : Ω) (l : List Ω), 0 < pathProd P x₀ l x →
        w x = (pathProd P x₀ l x).toReal / (revPathProd P x₀ l x).toReal :=
      fun x l hl => hratio x _ l (hirr x₀ x).choose_spec hl
    have hw_pos : ∀ x, 0 < w x := fun x =>
      div_pos (ENNReal.toReal_pos (hirr x₀ x).choose_spec.ne' (pathProd_ne_top P x₀ x _))
        (ENNReal.toReal_pos (pos_revPathProd_of_pos_pathProd hirr hkol
          (hirr x₀ x).choose_spec).ne' (revPathProd_ne_top P x₀ x _))
    have hbal_real : ∀ x y, w x * (P x y).toReal = w y * (P y x).toReal := by
      intro x y
      by_cases hxy : P x y = 0
      · have hyx : P y x = 0 := by
          by_contra hne
          have hrev := pos_revPathProd_of_pos_pathProd hirr hkol
            (show 0 < pathProd P y [] x by simpa [pathProd] using pos_iff_ne_zero.mpr hne)
          simp [revPathProd, hxy] at hrev
        simp [hxy, hyx]
      · have hxy_pos : 0 < P x y := pos_iff_ne_zero.mpr hxy
        have hyx_pos : 0 < P y x := by
          simpa [revPathProd] using pos_revPathProd_of_pos_pathProd hirr hkol
            (show 0 < pathProd P x [] y by simpa [pathProd] using hxy_pos)
        let l := (hirr x₀ x).choose
        have hl : 0 < pathProd P x₀ l x := (hirr x₀ x).choose_spec
        have hrl : 0 < revPathProd P x₀ l x := pos_revPathProd_of_pos_pathProd hirr hkol hl
        have hp_app : pathProd P x₀ (l ++ [x]) y = pathProd P x₀ l x * P x y := by
          simpa [pathProd] using pathProd_append P x₀ x y l []
        have hr_app : revPathProd P x₀ (l ++ [x]) y = P y x * revPathProd P x₀ l x := by
          simpa [revPathProd] using revPathProd_append P x₀ x y l []
        rw [hw_eq x l hl, hw_eq y (l ++ [x]) (hp_app ▸ ENNReal.mul_pos hl.ne' hxy_pos.ne'),
          hp_app, hr_app, ENNReal.toReal_mul, ENNReal.toReal_mul]
        have hrl_pos : 0 < (revPathProd P x₀ l x).toReal :=
          ENNReal.toReal_pos hrl.ne' (revPathProd_ne_top P x₀ x l)
        have hyx_rpos : 0 < (P y x).toReal :=
          ENNReal.toReal_pos hyx_pos.ne' ((P y).apply_ne_top x)
        field_simp [hrl_pos.ne', hyx_rpos.ne']
    let Z : ℝ := ∑ z : Ω, w z
    have hZ_pos : 0 < Z := sum_pos (fun z _ => hw_pos z) univ_nonempty
    let πFun : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (w x / Z)
    have hπsum : HasSum πFun 1 := by
      have hsum1 : ∑ x : Ω, πFun x = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hw_pos x).le hZ_pos.le),
          ← sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one]
      exact hsum1 ▸ hasSum_fintype πFun
    refine ⟨⟨πFun, hπsum⟩, fun x => (ENNReal.ofReal_pos.mpr (div_pos (hw_pos x) hZ_pos)).ne',
      fun x y => ?_⟩
    change ENNReal.ofReal (w x / Z) * P x y = ENNReal.ofReal (w y / Z) * P y x
    rw [← ENNReal.ofReal_toReal ((P x).apply_ne_top y),
      ← ENNReal.ofReal_toReal ((P y).apply_ne_top x),
      ← ENNReal.ofReal_mul (div_nonneg (hw_pos x).le hZ_pos.le),
      ← ENNReal.ofReal_mul (div_nonneg (hw_pos y).le hZ_pos.le)]
    congr 1; linear_combination hbal_real x y / Z

end LazinessAndIrreducibility

/-! ### Mixing-Time Bounds via Eigenvalue Gap (`main.tex:781-790`) -/

section MixingTimeBounds

variable {Ω : Type*} [Fintype Ω] [Nontrivial Ω]

/-- **Levin–Peres Mixing-Time Bounds** (`main.tex:781-790`): for a reversible Markov chain `P`
with stationary distribution `π` having minimum weight `π_min > 0` and eigenvalue gap
`δ = P.absSpectralGap π > 0`, the mixing time `t_mix = P.mixingTime π (1 / 4)` satisfies
`log 2 * (δ⁻¹ - 1) ≤ t_mix ≤ δ⁻¹ * log (4 / π_min)`. -/
theorem mixingTime_bounds {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) {π_min : ℝ} (hpos : 0 < π_min)
    (hmin : ∀ x, π_min ≤ (π x).toReal) (hgap : 0 < P.absSpectralGap π) :
    (∀ t : ℕ, P.mixingTime π (1 / 4) ≤ t →
      Real.log 2 * ((P.absSpectralGap π)⁻¹ - 1) ≤ (t : ℝ)) ∧
    ∃ t : ℕ, P.mixingTime π (1 / 4) ≤ t ∧
      (t : ℝ) ≤ (P.absSpectralGap π)⁻¹ * Real.log (4 / π_min) := by
  have hπ_ne : ∀ x, π x ≠ 0 := by
    intro x hx
    have := hmin x
    rw [hx, ENNReal.toReal_zero] at this
    linarith
  constructor
  · intro t ht
    have hlb := hrev.inv_absSpectralGap_sub_one_mul_log_le_mixingTime hπ_ne hgap
      (by norm_num : (0 : ℝ) < 1 / 4) ht
    have h2 : (1 : ℝ) / (2 * (1 / 4)) = 2 := by norm_num
    rw [h2] at hlb
    linarith
  · set L : ℝ := (1 / 2) * Real.log (1 / π_min) + Real.log (1 / (2 * (1 / 4 : ℝ)))
    set t : ℕ := ⌈(P.absSpectralGap π)⁻¹ * L⌉₊
    refine ⟨t, hrev.mixingTime_le_of_absSpectralGap_pos hpos hmin hgap (by norm_num), ?_⟩
    have hL_eq : L = (1 / 2) * Real.log (4 / π_min) := by
      have h4 : (4 : ℝ) / π_min = 4 * (1 / π_min) := by ring
      have h2 : (1 : ℝ) / (2 * (1 / 4 : ℝ)) = 2 := by norm_num
      have hlog4 : Real.log (4 * (1 / π_min)) = 2 * Real.log 2 + Real.log (1 / π_min) := by
        rw [Real.log_mul (by norm_num) (by positivity),
          show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        ring
      rw [h4, hlog4]; simp only [L, h2]; ring
    have hcard : 2 ≤ Fintype.card Ω := Fintype.one_lt_card
    have hpi_le_half : π_min ≤ 1 / 2 := by
      have hsum_ge : (Fintype.card Ω : ℝ) * π_min ≤ ∑ x : Ω, (π x).toReal :=
        (by simp : (Fintype.card Ω : ℝ) * π_min = ∑ _x : Ω, π_min).trans_le
          (sum_le_sum fun x _ => hmin x)
      have hsum1 : ∑ x : Ω, (π x).toReal = 1 := by
        have htsum : ∑' x : Ω, π x = 1 := π.tsum_coe
        rw [tsum_fintype] at htsum
        have h := congrArg ENNReal.toReal htsum
        rwa [ENNReal.toReal_sum (fun x _ => π.apply_ne_top x), ENNReal.toReal_one] at h
      have hcard_r : (2 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast hcard
      nlinarith
    have h4div : (8 : ℝ) ≤ 4 / π_min := (le_div_iff₀ hpos).mpr (by linarith)
    have hlog8_ge2 : (2 : ℝ) ≤ Real.log 8 := by
      have hpow : ((14 / 15 : ℝ)) ^ 30 ≤ Real.exp (-2) := by
        rw [show (-2 : ℝ) = (30 : ℕ) * (-1 / 15) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 15)]) 30
      have hgt : (1 / 8 : ℝ) < ((14 / 15 : ℝ)) ^ 30 := by norm_num
      have hexp2 : Real.exp 2 < 8 := by
        have hpos_e : 0 < Real.exp 2 := Real.exp_pos 2
        have hneg : (Real.exp 2)⁻¹ = Real.exp (-2) := (Real.exp_neg 2).symm
        have hlt : (8 : ℝ)⁻¹ < (Real.exp 2)⁻¹ := by linarith
        exact (inv_lt_inv₀ (by norm_num) hpos_e).mp hlt
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp2.le
    have hL_ge_one : 1 ≤ L := by
      rw [hL_eq]
      linarith [Real.log_le_log (by norm_num) h4div]
    have hinv_ge1 : 1 ≤ (P.absSpectralGap π)⁻¹ :=
      (one_le_inv₀ hgap).mpr (P.absSpectralGap_le_one π)
    have hx_ge1 : 1 ≤ (P.absSpectralGap π)⁻¹ * L := by nlinarith
    have hceil_lt : (t : ℝ) < (P.absSpectralGap π)⁻¹ * L + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2L : (P.absSpectralGap π)⁻¹ * Real.log (4 / π_min) =
        2 * ((P.absSpectralGap π)⁻¹ * L) := by rw [hL_eq]; ring
    linarith

end MixingTimeBounds

/-! ### Conductance, Cheeger's Inequality, and Congestion (`main.tex:795-845`) -/

section ConductanceAndCongestion

variable {Ω : Type*}

/-- Ergodic flow `Q(S, T) = ∑_{x ∈ S, y ∈ T} π_x P(x, y)` (`main.tex:796`). -/
noncomputable def ergodicFlow (P : MarkovChain Ω) (π : PMF Ω) (S T : Finset Ω) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T, (π x).toReal * (P x y).toReal

/-- Stationary mass `π(S) = ∑_{x ∈ S} π_x` (`main.tex:798`). -/
noncomputable def piMass (π : PMF Ω) (S : Finset Ω) : ℝ :=
  ∑ x ∈ S, (π x).toReal

/-- Formula for `piMass`. -/
theorem piMass_eq (π : PMF Ω) (S : Finset Ω) : piMass π S = ∑ x ∈ S, (π x).toReal := by rfl

/-- Bottleneck ratio `Φ(S) = Q(S, Sᶜ) / π(S)` (`main.tex:800`). -/
noncomputable def bottleneckRatio [Fintype Ω] [DecidableEq Ω] (P : MarkovChain Ω) (π : PMF Ω)
    (S : Finset Ω) : ℝ :=
  ergodicFlow P π S Sᶜ / piMass π S

/-- Conductance `Φ(P, π) = min_{S : 0 < π(S) ≤ 1/2} Φ(S)` (`main.tex:801-804`). -/
noncomputable def conductance [Fintype Ω] [DecidableEq Ω] (P : MarkovChain Ω) (π : PMF Ω) : ℝ :=
  ⨅ S : {S : Finset Ω // 0 < piMass π S ∧ piMass π S ≤ 1 / 2}, bottleneckRatio P π S.1

/-- `piMass` is non-negative. -/
theorem piMass_nonneg (π : PMF Ω) (S : Finset Ω) : 0 ≤ piMass π S :=
  sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- `piMass` of `univ` equals `1`. -/
theorem piMass_univ [Fintype Ω] (π : PMF Ω) : piMass π univ = 1 := by
  unfold piMass
  have htsum : ∑' x : Ω, π x = 1 := π.tsum_coe
  rw [tsum_fintype] at htsum
  have h := congrArg ENNReal.toReal htsum
  rwa [ENNReal.toReal_sum (fun x _ => π.apply_ne_top x), ENNReal.toReal_one] at h

/-- `piMass π S + piMass π Sᶜ = 1`. -/
theorem piMass_add_compl [Fintype Ω] [DecidableEq Ω] (π : PMF Ω) (S : Finset Ω) :
    piMass π S + piMass π Sᶜ = 1 := by
  unfold piMass
  rw [sum_add_sum_compl, ← piMass, piMass_univ]

/-- `ergodicFlow` is non-negative. -/
theorem ergodicFlow_nonneg (P : MarkovChain Ω) (π : PMF Ω) (S T : Finset Ω) :
    0 ≤ ergodicFlow P π S T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- For a reversible chain, `Q(S, T) = Q(T, S)`. -/
theorem ergodicFlow_comm {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) (S T : Finset Ω) :
    ergodicFlow P π S T = ergodicFlow P π T S := by
  unfold ergodicFlow
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hrev.toReal_mul_eq x y

private theorem dirichletForm_eq_half_sum [Fintype Ω] {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) (f : Ω → ℝ) :
    P.dirichletForm π f =
      (1 / 2) * ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (f x - f y) ^ 2 := by
  have hP1 : ∀ x, ∑ y, (P x y).toReal = 1 := fun x => by
    have h := (P x).tsum_coe; rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun y _ => (P x).apply_ne_top y), ENNReal.toReal_one] at h'
  have h1 : ∑ x, ∑ y, (π x).toReal * (P x y).toReal * f x ^ 2 =
      ∑ x, (π x).toReal * f x ^ 2 := sum_congr rfl fun x _ => by
    calc ∑ y, (π x).toReal * (P x y).toReal * f x ^ 2
        = (π x).toReal * f x ^ 2 * ∑ y, (P x y).toReal := by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ = (π x).toReal * f x ^ 2 := by rw [hP1 x, mul_one]
  have h2 : ∑ x, ∑ y, (π x).toReal * (P x y).toReal * f y ^ 2 =
      ∑ y, (π y).toReal * f y ^ 2 := by
    rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
    calc ∑ x, (π x).toReal * (P x y).toReal * f y ^ 2
        = ∑ x, (π y).toReal * (P y x).toReal * f y ^ 2 :=
          sum_congr rfl fun x _ => by rw [hrev.toReal_mul_eq x y]
      _ = (π y).toReal * f y ^ 2 * ∑ x, (P y x).toReal := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = (π y).toReal * f y ^ 2 := by rw [hP1 y, mul_one]
  have h3 : ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (f x * f y) =
      ∑ x, (π x).toReal * f x * P.stepOp f x := sum_congr rfl fun x _ => by
    rw [stepOp_apply, mul_sum]; exact sum_congr rfl fun y _ => by ring
  have hexp : ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (f x - f y) ^ 2 =
      (∑ x, ∑ y, (π x).toReal * (P x y).toReal * f x ^ 2) -
        2 * (∑ x, ∑ y, (π x).toReal * (P x y).toReal * (f x * f y)) +
        ∑ x, ∑ y, (π x).toReal * (P x y).toReal * f y ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [hrev.dirichletForm_eq_sub, hexp, h1, h2, h3]; ring

private theorem nonempty_validCut [Finite Ω] [Nontrivial Ω] {π : PMF Ω} (hπ : ∀ x, π x ≠ 0) :
    Nonempty {S : Finset Ω // 0 < piMass π S ∧ piMass π S ≤ 1 / 2} := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
  have ha : 0 < (π a).toReal := ENNReal.toReal_pos (hπ a) (π.apply_ne_top a)
  have hb : 0 < (π b).toReal := ENNReal.toReal_pos (hπ b) (π.apply_ne_top b)
  have hsum : (π a).toReal + (π b).toReal ≤ 1 := by
    have hle := sum_le_sum_of_subset_of_nonneg (subset_univ ({a, b} : Finset Ω))
      (fun x _ _ => ENNReal.toReal_nonneg (a := π x))
    rw [sum_pair hab, ← piMass, piMass_univ] at hle
    exact hle
  by_cases ha_half : (π a).toReal ≤ 1 / 2
  · exact ⟨⟨{a}, by simp [piMass, ha], by simp [piMass]; linarith⟩⟩
  · exact ⟨⟨{b}, by simp [piMass, hb], by simp [piMass]; linarith⟩⟩

/-- `conductance` is non-negative. -/
theorem conductance_nonneg [Fintype Ω] [DecidableEq Ω] (P : MarkovChain Ω) (π : PMF Ω) :
    0 ≤ conductance P π :=
  Real.iInf_nonneg fun S => div_nonneg (ergodicFlow_nonneg P π S.1 S.1ᶜ) S.2.1.le

/-- `conductance P π ≤ bottleneckRatio P π S` for every cut `S` with `0 < π(S) ≤ 1/2`. -/
theorem conductance_le_bottleneckRatio [Fintype Ω] [DecidableEq Ω] (P : MarkovChain Ω) (π : PMF Ω)
    (S : Finset Ω) (hpos : 0 < piMass π S) (hle : piMass π S ≤ 1 / 2) :
    conductance P π ≤ bottleneckRatio P π S := by
  unfold conductance
  have hbdd : BddBelow (Set.range fun T :
      {T : Finset Ω // 0 < piMass π T ∧ piMass π T ≤ 1 / 2} => bottleneckRatio P π T.1) :=
    ⟨0, by rintro r ⟨T, rfl⟩; exact div_nonneg (ergodicFlow_nonneg P π T.1 T.1ᶜ) T.2.1.le⟩
  exact ciInf_le hbdd ⟨S, hpos, hle⟩

/-- `c ≤ conductance P π` iff `c * π(S) ≤ Q(S, Sᶜ)` for every cut `S` with `0 < π(S) ≤ 1/2`. -/
theorem le_conductance_iff [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω] {P : MarkovChain Ω}
    {π : PMF Ω} (hπ : ∀ x, π x ≠ 0) {c : ℝ} :
    c ≤ conductance P π ↔
      ∀ S : Finset Ω, 0 < piMass π S → piMass π S ≤ 1 / 2 →
        c * piMass π S ≤ ergodicFlow P π S Sᶜ := by
  have := nonempty_validCut hπ
  constructor
  · intro hc S hpos hle
    exact (le_div_iff₀ hpos).mp (hc.trans (conductance_le_bottleneckRatio P π S hpos hle))
  · intro h; exact le_ciInf fun S => (le_div_iff₀ S.2.1).mpr (h S.1 S.2.1 S.2.2)

/-- Upper Cheeger bound (`main.tex:810`): `P.spectralGap π ≤ 2 * conductance P π`. -/
theorem spectralGap_le_two_mul_conductance [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω]
    {P : MarkovChain Ω} {π : PMF Ω} (hrev : P.IsReversible π) (hπ : ∀ x, π x ≠ 0) :
    P.spectralGap π ≤ 2 * conductance P π := by
  have hle : P.spectralGap π / 2 ≤ conductance P π := by
    rw [le_conductance_iff hπ]
    intro S hpos hhalf
    let f : Ω → ℝ := fun x => if x ∈ S then 1 else 0
    have hmean : ∑ x, (π x).toReal * f x = piMass π S := by
      simp only [f, piMass, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    have hvar : ∑ x, (π x).toReal * (f x - ∑ y, (π y).toReal * f y) ^ 2 =
        piMass π S * (1 - piMass π S) := by
      rw [hmean, ← sum_add_sum_compl S]
      have h1 : ∑ x ∈ S, (π x).toReal * (f x - piMass π S) ^ 2 =
          piMass π S * (1 - piMass π S) ^ 2 := by
        calc ∑ x ∈ S, (π x).toReal * (f x - piMass π S) ^ 2
            = ∑ x ∈ S, (π x).toReal * (1 - piMass π S) ^ 2 :=
              sum_congr rfl fun x hx => by simp [f, hx]
          _ = piMass π S * (1 - piMass π S) ^ 2 := by rw [← sum_mul]; rfl
      have h2 : ∑ x ∈ Sᶜ, (π x).toReal * (f x - piMass π S) ^ 2 =
          piMass π Sᶜ * (0 - piMass π S) ^ 2 := by
        calc ∑ x ∈ Sᶜ, (π x).toReal * (f x - piMass π S) ^ 2
            = ∑ x ∈ Sᶜ, (π x).toReal * (0 - piMass π S) ^ 2 :=
              sum_congr rfl fun x hx => by simp [f, mem_compl.mp hx]
          _ = piMass π Sᶜ * (0 - piMass π S) ^ 2 := by rw [← sum_mul]; rfl
      rw [h1, h2, show piMass π Sᶜ = 1 - piMass π S by linarith [piMass_add_compl π S]]; ring
    have hdir : P.dirichletForm π f = ergodicFlow P π S Sᶜ := by
      have h1 : P.dirichletForm π f =
          (1 / 2) * (ergodicFlow P π S Sᶜ + ergodicFlow P π Sᶜ S) := by
        rw [dirichletForm_eq_half_sum hrev f]; unfold ergodicFlow
        congr 1; rw [← sum_add_sum_compl S]; congr 1
        · refine sum_congr rfl fun x hx => ?_
          rw [← sum_add_sum_compl S, sum_eq_zero (fun y hy => by simp [f, hx, hy]), zero_add]
          exact sum_congr rfl fun y hy => by simp [f, hx, mem_compl.mp hy]
        · refine sum_congr rfl fun x hx => ?_
          rw [← sum_add_sum_compl S]
          have hSc : ∑ y ∈ Sᶜ, (π x).toReal * (P x y).toReal * (f x - f y) ^ 2 = 0 :=
            sum_eq_zero fun y hy => by simp [f, mem_compl.mp hx, mem_compl.mp hy]
          rw [hSc, add_zero]
          exact sum_congr rfl fun y hy => by simp [f, mem_compl.mp hx, hy]
      rw [h1, ergodicFlow_comm hrev Sᶜ S]; ring
    have hgap := P.spectralGap_mul_le_dirichletForm π f
    rw [hvar, hdir] at hgap
    have hgnn : 0 ≤ P.spectralGap π := P.spectralGap_nonneg π
    have hmul : P.spectralGap π / 2 * piMass π S ≤
        P.spectralGap π * (piMass π S * (1 - piMass π S)) := by
      nlinarith [mul_nonneg hgnn hpos.le]
    exact hmul.trans hgap
  linarith

/-- Helper: coarea inequality for a non-negative function `u : Ω → ℝ` supported on a set of
stationary mass at most `1 / 2`. -/
private theorem coarea_bound [Fintype Ω] [DecidableEq Ω] {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) {u : Ω → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hsupp : piMass π (univ.filter fun x => 0 < u x) ≤ 1 / 2) :
    conductance P π * (∑ x, (π x).toReal * u x ^ 2) ≤
      (1 / 2) * ∑ x, ∑ y, (π x).toReal * (P x y).toReal * |u x ^ 2 - u y ^ 2| := by
  let vals : List ℝ := (univ.image u).sort (· ≤ ·)
  let seq : ℕ → ℝ := fun i => if h : i < vals.length then vals[i] else 0
  have hmem : ∀ x, u x ∈ vals := fun x =>
    (mem_sort (· ≤ ·)).mpr (mem_image_of_mem u (mem_univ x))
  have hsorted : vals.Pairwise (· ≤ ·) := pairwise_sort _ _
  have hmono : ∀ i j, i ≤ j → j < vals.length → seq i ≤ seq j := by
    intro i j hij hj
    have hi : i < vals.length := lt_of_le_of_lt hij hj
    simp only [seq, hi, hj, ↓reduceDIte]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted i j hi hj hlt
  have hseq_nn : ∀ i, 0 ≤ seq i := by
    intro i
    by_cases hi : i < vals.length
    · simp only [seq, hi, ↓reduceDIte]
      have hm : vals[i] ∈ univ.image u := (mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
      obtain ⟨x, -, hx⟩ := mem_image.mp hm
      exact hx ▸ hu_nn x
    · simp [seq, hi]
  let n := vals.length
  let diff : ℕ → ℝ := fun i =>
    if i = 0 then seq 0 ^ 2 else seq i ^ 2 - seq (i - 1) ^ 2
  have hdiff_nn : ∀ i < n, 0 ≤ diff i := by
    intro i hi
    by_cases h0 : i = 0
    · simp [diff, h0, sq_nonneg]
    · simp only [diff, h0, ↓reduceIte, sub_nonneg]
      have hle : seq (i - 1) ≤ seq i := hmono (i - 1) i (by omega) hi
      nlinarith [hseq_nn (i - 1), hseq_nn i]
  let lvl : ℕ → Finset Ω := fun i => univ.filter fun x => seq i ≤ u x
  have htel : ∀ x, u x ^ 2 = ∑ i ∈ range n, if x ∈ lvl i then diff i else 0 := by
    intro x
    obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp (hmem x)
    have hseqk : seq k = u x := by simp [seq, hk, hxk]
    have hmem_iff : ∀ i < n, x ∈ lvl i ↔ i ≤ k := by
      intro i hi
      simp only [lvl, mem_filter, mem_univ, true_and, ← hseqk]
      constructor
      · intro hle
        by_contra hgt
        push Not at hgt
        have hlt : seq k ≤ seq i := hmono k i hgt.le hi
        have heq : seq i = seq k := le_antisymm hle hlt
        have hnodup : vals.Nodup := sort_nodup _ _
        have hk' : k < vals.length := hk
        have hi' : i < vals.length := hi
        simp only [seq, hi', hk', ↓reduceDIte] at heq
        exact (Nat.ne_of_gt hgt) ((List.Nodup.getElem_inj_iff hnodup).mp heq)
      · intro hik; exact hmono i k hik hk
    have hsum_eq : (∑ i ∈ range n, if x ∈ lvl i then diff i else 0) =
        ∑ i ∈ range (k + 1), diff i := by
      have h1 : (∑ i ∈ range n, if x ∈ lvl i then diff i else 0) =
          ∑ i ∈ (range n).filter (· ≤ k), diff i := by
        rw [sum_filter]
        exact sum_congr rfl fun i hi => by
          rw [if_congr (hmem_iff i (mem_range.mp hi)) rfl rfl]
      rw [h1]
      congr 1
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [hsum_eq]
    have hrec : ∀ m, m < n → ∑ i ∈ range (m + 1), diff i = seq m ^ 2 := by
      intro m hm
      induction m with
      | zero => simp [diff]
      | succ m ihm =>
        rw [sum_range_succ, ihm (by omega)]
        simp [diff]
    rw [hrec k hk, hseqk]
  have htel_abs : ∀ x y, |u x ^ 2 - u y ^ 2| =
      ∑ i ∈ range n, if (x ∈ lvl i ∧ y ∉ lvl i) ∨ (y ∈ lvl i ∧ x ∉ lvl i) then diff i else 0 := by
    intro x y
    wlog hxy : u y ≤ u x generalizing x y
    · rw [abs_sub_comm, this y x (le_of_not_ge hxy)]
      exact sum_congr rfl fun i _ => by simp only [or_comm]
    have hsq : u y ^ 2 ≤ u x ^ 2 := by nlinarith [hu_nn x, hu_nn y]
    rw [abs_of_nonneg (sub_nonneg.mpr hsq), htel x, htel y, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ lvl i <;> by_cases hy : y ∈ lvl i
    · simp [hx, hy]
    · simp [hx, hy]
    · exfalso
      simp only [lvl, mem_filter, mem_univ, true_and] at hx hy
      exact hx (hy.trans hxy)
    · simp [hx, hy]
  have hvar_eq : ∑ x, (π x).toReal * u x ^ 2 =
      ∑ i ∈ range n, diff i * piMass π (lvl i) := by
    calc ∑ x, (π x).toReal * u x ^ 2
        = ∑ x, ∑ i ∈ range n, if x ∈ lvl i then (π x).toReal * diff i else 0 := by
          refine sum_congr rfl fun x _ => ?_
          rw [htel x, mul_sum]
          exact sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = ∑ i ∈ range n, ∑ x, if x ∈ lvl i then (π x).toReal * diff i else 0 := sum_comm
      _ = ∑ i ∈ range n, diff i * piMass π (lvl i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, piMass, mul_sum]
          exact sum_congr rfl fun x _ => mul_comm _ _
  have hflow_eq : (1 / 2) * ∑ x, ∑ y, (π x).toReal * (P x y).toReal * |u x ^ 2 - u y ^ 2| =
      ∑ i ∈ range n, diff i * ergodicFlow P π (lvl i) (lvl i)ᶜ := by
    have h1 : ∑ x, ∑ y, (π x).toReal * (P x y).toReal * |u x ^ 2 - u y ^ 2| =
        ∑ i ∈ range n, diff i *
          (ergodicFlow P π (lvl i) (lvl i)ᶜ + ergodicFlow P π (lvl i)ᶜ (lvl i)) := by
      calc ∑ x, ∑ y, (π x).toReal * (P x y).toReal * |u x ^ 2 - u y ^ 2|
          = ∑ x, ∑ y, ∑ i ∈ range n,
              if (x ∈ lvl i ∧ y ∉ lvl i) ∨ (y ∈ lvl i ∧ x ∉ lvl i) then
                (π x).toReal * (P x y).toReal * diff i
              else 0 := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            rw [htel_abs x y, mul_sum]
            exact sum_congr rfl fun i _ => by split_ifs <;> ring
        _ = ∑ i ∈ range n, ∑ x, ∑ y,
              if (x ∈ lvl i ∧ y ∉ lvl i) ∨ (y ∈ lvl i ∧ x ∉ lvl i) then
                (π x).toReal * (P x y).toReal * diff i
              else 0 := by
            refine (sum_congr rfl fun x _ => sum_comm).trans ?_
            exact sum_comm
        _ = ∑ i ∈ range n, diff i *
              (ergodicFlow P π (lvl i) (lvl i)ᶜ + ergodicFlow P π (lvl i)ᶜ (lvl i)) := by
            refine sum_congr rfl fun i _ => ?_
            rw [mul_add, ergodicFlow, ergodicFlow, mul_sum, mul_sum, ← sum_add_sum_compl (lvl i)]
            congr 1
            · refine sum_congr rfl fun x hx => ?_
              rw [mul_sum, ← sum_add_sum_compl (lvl i),
                sum_eq_zero (fun y hy => by simp [hx, hy]), zero_add]
              exact sum_congr rfl fun y hy => by simp [hx, mem_compl.mp hy]; ring
            · refine sum_congr rfl fun x hx => ?_
              rw [mul_sum, ← sum_add_sum_compl (lvl i)]
              have hSc : ∑ y ∈ (lvl i)ᶜ,
                  (if (x ∈ lvl i ∧ y ∉ lvl i) ∨ (y ∈ lvl i ∧ x ∉ lvl i) then
                    (π x).toReal * (P x y).toReal * diff i else 0) = 0 :=
                sum_eq_zero fun y hy => by simp [mem_compl.mp hx, mem_compl.mp hy]
              rw [hSc, add_zero]
              exact sum_congr rfl fun y hy => by simp [mem_compl.mp hx, hy]; ring
    rw [h1, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ergodicFlow_comm hrev (lvl i)ᶜ (lvl i)]
    ring
  rw [hvar_eq, hflow_eq, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i < n := mem_range.mp hi
  by_cases hseq0 : seq i = 0
  · have hdiff0 : diff i = 0 := by
      by_cases h0 : i = 0
      · subst h0; simp [diff, hseq0]
      · have hle : seq (i - 1) ≤ seq i := hmono (i - 1) i (by omega) hi'
        have hprev0 : seq (i - 1) = 0 := le_antisymm (hle.trans_eq hseq0) (hseq_nn (i - 1))
        simp [diff, h0, hseq0, hprev0]
    simp [hdiff0]
  · have hseq_pos : 0 < seq i := lt_of_le_of_ne (hseq_nn i) (Ne.symm hseq0)
    have hsub : lvl i ⊆ univ.filter fun x => 0 < u x := by
      intro x hx
      simp only [lvl, mem_filter, mem_univ, true_and] at hx ⊢
      exact lt_of_lt_of_le hseq_pos hx
    have hmass_le : piMass π (lvl i) ≤ 1 / 2 :=
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg).trans hsupp
    by_cases hmass0 : piMass π (lvl i) = 0
    · rw [hmass0, mul_zero, mul_zero]
      exact mul_nonneg (hdiff_nn i hi') (ergodicFlow_nonneg P π _ _)
    · have hmass_pos : 0 < piMass π (lvl i) :=
        lt_of_le_of_ne (piMass_nonneg π _) (Ne.symm hmass0)
      have hcut := conductance_le_bottleneckRatio P π (lvl i) hmass_pos hmass_le
      have hcut' : conductance P π * piMass π (lvl i) ≤ ergodicFlow P π (lvl i) (lvl i)ᶜ :=
        (le_div_iff₀ hmass_pos).mp hcut
      calc conductance P π * (diff i * piMass π (lvl i))
          = diff i * (conductance P π * piMass π (lvl i)) := by ring
        _ ≤ diff i * ergodicFlow P π (lvl i) (lvl i)ᶜ :=
            mul_le_mul_of_nonneg_left hcut' (hdiff_nn i hi')

/-- Lower Cheeger bound (`main.tex:810`): `conductance P π ^ 2 / 2 ≤ P.spectralGap π`. -/
theorem conductance_sq_div_two_le_spectralGap [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω]
    {P : MarkovChain Ω} {π : PMF Ω} (hrev : P.IsReversible π) (hπ : ∀ x, π x ≠ 0) :
    conductance P π ^ 2 / 2 ≤ P.spectralGap π := by
  obtain ⟨f, hf_ne, hf_mean, hf_eig⟩ := hrev.exists_eigenfunction_eq_one_sub_spectralGap hπ
  -- Step 1: Pick a π-median `m` of `f` so both `{f > m}` and `{f < m}` have π-mass ≤ 1/2.
  have himg_ne : (univ.image f).Nonempty := by
    obtain ⟨x₀⟩ : Nonempty Ω := inferInstance; exact ⟨f x₀, mem_image_of_mem f (mem_univ x₀)⟩
  have hgood_ne : ((univ.image f).filter fun v =>
      1 / 2 ≤ piMass π (univ.filter fun x => f x ≤ v)).Nonempty := by
    refine ⟨(univ.image f).max' himg_ne, mem_filter.mpr ⟨max'_mem _ himg_ne, ?_⟩⟩
    have hall : (univ.filter fun x => f x ≤ (univ.image f).max' himg_ne) = univ := by
      ext x; simp [le_max' _ (f x) (mem_image_of_mem f (mem_univ x))]
    rw [hall, piMass_univ]; norm_num
  set m := ((univ.image f).filter fun v =>
      1 / 2 ≤ piMass π (univ.filter fun x => f x ≤ v)).min' hgood_ne
  have hm_le : 1 / 2 ≤ piMass π (univ.filter fun x => f x ≤ m) :=
    (mem_filter.mp (min'_mem _ hgood_ne)).2
  have hgt_half : piMass π (univ.filter fun x => m < f x) ≤ 1 / 2 := by
    have hcompl : (univ.filter fun x => f x ≤ m)ᶜ = univ.filter fun x => m < f x := by
      ext x; simp [not_le]
    rw [← hcompl]; linarith [piMass_add_compl π (univ.filter fun x => f x ≤ m)]
  have hlt_half : piMass π (univ.filter fun x => f x < m) ≤ 1 / 2 := by
    by_cases hlt_empty : (univ.filter fun x => f x < m) = ∅
    · simp [hlt_empty, piMass]
    · obtain ⟨x₁, hx₁⟩ := nonempty_iff_ne_empty.mpr hlt_empty
      have hsub_ne : ((univ.filter fun x => f x < m).image f).Nonempty :=
        ⟨f x₁, mem_image_of_mem f hx₁⟩
      set v := ((univ.filter fun x => f x < m).image f).max' hsub_ne
      have hv_mem : v ∈ (univ.filter fun x => f x < m).image f := max'_mem _ hsub_ne
      obtain ⟨x₂, hx₂, hfx₂⟩ := mem_image.mp hv_mem
      have hv_lt : v < m := hfx₂ ▸ (mem_filter.mp hx₂).2
      have hv_img : v ∈ univ.image f := hfx₂ ▸ mem_image_of_mem f (mem_univ x₂)
      have hv_not : ¬ (1 / 2 ≤ piMass π (univ.filter fun x => f x ≤ v)) := fun hge => by
        have hmin := Finset.min'_le
          ((univ.image f).filter fun u => 1 / 2 ≤ piMass π (univ.filter fun x => f x ≤ u))
          v (mem_filter.mpr ⟨hv_img, hge⟩)
        linarith
      have hset_eq : (univ.filter fun x => f x < m) = univ.filter fun x => f x ≤ v := by
        ext x; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun hlt => le_max' _ (f x) (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ x, hlt⟩)),
          fun hle => lt_of_le_of_lt hle hv_lt⟩
      rw [hset_eq]; linarith
  -- Step 2: Split `f - m = g - h` into non-negative parts `g` and `h`.
  let g : Ω → ℝ := fun x => max (f x - m) 0
  let h : Ω → ℝ := fun x => max (m - f x) 0
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_max_right _ _
  have hh_nn : ∀ x, 0 ≤ h x := fun x => le_max_right _ _
  have hsq_split : ∀ x, (f x - m) ^ 2 = g x ^ 2 + h x ^ 2 := by
    intro x
    by_cases hfm : m ≤ f x
    · simp [g, h, max_eq_left (sub_nonneg.mpr hfm), max_eq_right (sub_nonpos.mpr hfm)]
    · push Not at hfm
      simp [g, h, max_eq_right (sub_nonpos.mpr hfm.le), max_eq_left (sub_nonneg.mpr hfm.le)]
      ring
  have hdir_split : P.dirichletForm π g + P.dirichletForm π h ≤ P.dirichletForm π f := by
    rw [← P.dirichletForm_sub_const π f m, dirichletForm_eq_half_sum hrev,
      dirichletForm_eq_half_sum hrev, dirichletForm_eq_half_sum hrev]
    rw [← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have hpt : (g x - g y) ^ 2 + (h x - h y) ^ 2 ≤ ((f x - m) - (f y - m)) ^ 2 := by
      have hab : ∀ a b : ℝ,
          (max a 0 - max b 0) ^ 2 + (max (-a) 0 - max (-b) 0) ^ 2 ≤ (a - b) ^ 2 := by
        intro a b
        rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
        · simp [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.mpr ha),
            max_eq_right (neg_nonpos.mpr hb)]
        · simp [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.mpr ha),
            max_eq_left (neg_nonneg.mpr hb)]
          nlinarith
        · simp [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.mpr ha),
            max_eq_right (neg_nonpos.mpr hb)]
          nlinarith
        · simp [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.mpr ha),
            max_eq_left (neg_nonneg.mpr hb)]
          ring_nf; exact le_rfl
      simpa [g, h, neg_sub] using hab (f x - m) (f y - m)
    have hwt : 0 ≤ (π x).toReal * (P x y).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    nlinarith
  have hdir_f : P.dirichletForm π f = P.spectralGap π * ∑ x, (π x).toReal * f x ^ 2 := by
    rw [hrev.dirichletForm_eq_sub, hf_eig]
    have hray : ∑ x, (π x).toReal * f x * ((1 - P.spectralGap π) • f) x =
        (1 - P.spectralGap π) * ∑ x, (π x).toReal * f x ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hray]; ring
  have hvar_shift : ∑ x, (π x).toReal * f x ^ 2 ≤ ∑ x, (π x).toReal * (f x - m) ^ 2 := by
    have hexp : ∑ x, (π x).toReal * (f x - m) ^ 2 =
        (∑ x, (π x).toReal * f x ^ 2) - 2 * m * (∑ x, (π x).toReal * f x) +
          m ^ 2 * piMass π univ := by
      unfold piMass
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [hexp, hf_mean, piMass_univ]
    nlinarith [sq_nonneg m]
  have hf_pos : 0 < ∑ x, (π x).toReal * f x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf_ne
    exact sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      ⟨x₀, mem_univ x₀, mul_pos (ENNReal.toReal_pos (hπ x₀) (π.apply_ne_top x₀))
        (sq_pos_iff.mpr hx₀)⟩
  have hsum_gh : ∑ x, (π x).toReal * (f x - m) ^ 2 =
      (∑ x, (π x).toReal * g x ^ 2) + ∑ x, (π x).toReal * h x ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [hsq_split x, mul_add]
  -- Step 3: Either `g` or `h` achieves Rayleigh quotient ≤ `P.spectralGap π`.
  have hchoose : ∃ u : Ω → ℝ, (∀ x, 0 ≤ u x) ∧
      piMass π (univ.filter fun x => 0 < u x) ≤ 1 / 2 ∧
      0 < ∑ x, (π x).toReal * u x ^ 2 ∧
      P.dirichletForm π u ≤ P.spectralGap π * ∑ x, (π x).toReal * u x ^ 2 := by
    have htot : P.dirichletForm π g + P.dirichletForm π h ≤
        P.spectralGap π * ((∑ x, (π x).toReal * g x ^ 2) + ∑ x, (π x).toReal * h x ^ 2) := by
      calc P.dirichletForm π g + P.dirichletForm π h
          ≤ P.dirichletForm π f := hdir_split
        _ = P.spectralGap π * ∑ x, (π x).toReal * f x ^ 2 := hdir_f
        _ ≤ P.spectralGap π * ∑ x, (π x).toReal * (f x - m) ^ 2 :=
            mul_le_mul_of_nonneg_left hvar_shift (P.spectralGap_nonneg π)
        _ = _ := by rw [hsum_gh]
    have hg_supp : (univ.filter fun x => 0 < g x) = univ.filter fun x => m < f x := by
      ext x; simp [g, sub_pos]
    have hh_supp : (univ.filter fun x => 0 < h x) = univ.filter fun x => f x < m := by
      ext x; simp [h, sub_pos]
    have hgnn : 0 ≤ ∑ x, (π x).toReal * g x ^ 2 :=
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hhnn : 0 ≤ ∑ x, (π x).toReal * h x ^ 2 :=
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    by_cases hg_ok : 0 < ∑ x, (π x).toReal * g x ^ 2 ∧
        P.dirichletForm π g ≤ P.spectralGap π * ∑ x, (π x).toReal * g x ^ 2
    · exact ⟨g, hg_nn, hg_supp ▸ hgt_half, hg_ok.1, hg_ok.2⟩
    · refine ⟨h, hh_nn, hh_supp ▸ hlt_half, ?_, ?_⟩
      · by_contra hh0
        push Not at hh0
        have hheq : ∑ x, (π x).toReal * h x ^ 2 = 0 := le_antisymm hh0 hhnn
        have hgpos : 0 < ∑ x, (π x).toReal * g x ^ 2 := by linarith
        have hdir_h : 0 ≤ P.dirichletForm π h := P.dirichletForm_nonneg π h
        rw [hheq, add_zero] at htot
        exact hg_ok ⟨hgpos, by linarith⟩
      · by_cases hg0 : ∑ x, (π x).toReal * g x ^ 2 = 0
        · have hdir_g : 0 ≤ P.dirichletForm π g := P.dirichletForm_nonneg π g
          rw [hg0, zero_add] at htot
          linarith
        · have hgpos : 0 < ∑ x, (π x).toReal * g x ^ 2 :=
            lt_of_le_of_ne hgnn (Ne.symm hg0)
          have hgt_g : P.spectralGap π * ∑ x, (π x).toReal * g x ^ 2 < P.dirichletForm π g := by
            by_contra hle; exact hg_ok ⟨hgpos, not_lt.mp hle⟩
          linarith
  obtain ⟨u, hu_nn, hu_supp, hu_pos, hu_dir⟩ := hchoose
  -- Step 4: Apply coarea + Cauchy-Schwarz on `u`.
  have hco := coarea_bound hrev hu_nn hu_supp
  have hcs : ((1 / 2) * ∑ x, ∑ y, (π x).toReal * (P x y).toReal * |u x ^ 2 - u y ^ 2|) ^ 2 ≤
      2 * P.dirichletForm π u * ∑ x, (π x).toReal * u x ^ 2 := by
    let w : Ω × Ω → ℝ := fun p => (π p.1).toReal * (P p.1 p.2).toReal
    have hw_nn : ∀ p, 0 ≤ w p := fun p => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hA_eq : ∑ x, ∑ y, (π x).toReal * (P x y).toReal * |u x ^ 2 - u y ^ 2| =
        ∑ p : Ω × Ω, (Real.sqrt (w p) * |u p.1 - u p.2|) *
          (Real.sqrt (w p) * (u p.1 + u p.2)) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      have habs : |u x ^ 2 - u y ^ 2| = |u x - u y| * (u x + u y) := by
        rw [show u x ^ 2 - u y ^ 2 = (u x - u y) * (u x + u y) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hu_nn x) (hu_nn y))]
      rw [habs]
      have hsq : Real.sqrt (w (x, y)) * Real.sqrt (w (x, y)) = w (x, y) :=
        Real.mul_self_sqrt (hw_nn (x, y))
      linear_combination -(|u x - u y| * (u x + u y)) * hsq
    have hcs_raw := sum_mul_sq_le_sq_mul_sq (univ : Finset (Ω × Ω))
      (fun p => Real.sqrt (w p) * |u p.1 - u p.2|)
      (fun p => Real.sqrt (w p) * (u p.1 + u p.2))
    rw [← hA_eq] at hcs_raw
    have hterm1 : ∑ p : Ω × Ω, (Real.sqrt (w p) * |u p.1 - u p.2|) ^ 2 =
        2 * P.dirichletForm π u := by
      rw [Fintype.sum_prod_type, dirichletForm_eq_half_sum hrev u]
      have h2 : 2 * ((1 / 2) * ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (u x - u y) ^ 2) =
          ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (u x - u y) ^ 2 := by ring
      rw [h2]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
        rw [mul_pow, Real.sq_sqrt (hw_nn (x, y)), sq_abs]
    have hterm2 : ∑ p : Ω × Ω, (Real.sqrt (w p) * (u p.1 + u p.2)) ^ 2 ≤
        4 * ∑ x, (π x).toReal * u x ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hle : ∑ x, ∑ y, (Real.sqrt (w (x, y)) * (u x + u y)) ^ 2 ≤
          ∑ x, ∑ y, 2 * w (x, y) * (u x ^ 2 + u y ^ 2) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        rw [mul_pow, Real.sq_sqrt (hw_nn (x, y))]
        nlinarith [sq_nonneg (u x - u y), hw_nn (x, y)]
      have hP1 : ∀ x, ∑ y, (P x y).toReal = 1 := fun x => by
        have h := (P x).tsum_coe; rw [tsum_fintype] at h
        have h' := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_sum (fun y _ => (P x).apply_ne_top y), ENNReal.toReal_one] at h'
      have hsum1 : ∑ x, ∑ y, w (x, y) * u x ^ 2 = ∑ x, (π x).toReal * u x ^ 2 :=
        sum_congr rfl fun x _ => by
          calc ∑ y, (π x).toReal * (P x y).toReal * u x ^ 2
              = (π x).toReal * u x ^ 2 * ∑ y, (P x y).toReal := by
                rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
            _ = (π x).toReal * u x ^ 2 := by rw [hP1 x, mul_one]
      have hsum2 : ∑ x, ∑ y, w (x, y) * u y ^ 2 = ∑ y, (π y).toReal * u y ^ 2 := by
        rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
        calc ∑ x, (π x).toReal * (P x y).toReal * u y ^ 2
            = ∑ x, (π y).toReal * (P y x).toReal * u y ^ 2 :=
              sum_congr rfl fun x _ => by rw [hrev.toReal_mul_eq x y]
          _ = (π y).toReal * u y ^ 2 * ∑ x, (P y x).toReal := by
              rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
          _ = (π y).toReal * u y ^ 2 := by rw [hP1 y, mul_one]
      have heq : ∑ x, ∑ y, 2 * w (x, y) * (u x ^ 2 + u y ^ 2) =
          4 * ∑ x, (π x).toReal * u x ^ 2 := by
        have hdist : ∀ x y, 2 * w (x, y) * (u x ^ 2 + u y ^ 2) =
            2 * (w (x, y) * u x ^ 2) + 2 * (w (x, y) * u y ^ 2) := fun _ _ => by ring
        simp_rw [hdist, sum_add_distrib, ← mul_sum, hsum1, hsum2]; ring
      exact hle.trans_eq heq
    rw [hterm1] at hcs_raw
    have hmul : (∑ x, ∑ y, (π x).toReal * (P x y).toReal * |u x ^ 2 - u y ^ 2|) ^ 2 ≤
        (2 * P.dirichletForm π u) * (4 * ∑ x, (π x).toReal * u x ^ 2) :=
      hcs_raw.trans (mul_le_mul_of_nonneg_left hterm2 (by linarith [P.dirichletForm_nonneg π u]))
    nlinarith
  have hsq_co : (conductance P π * ∑ x, (π x).toReal * u x ^ 2) ^ 2 ≤
      2 * (P.spectralGap π * ∑ x, (π x).toReal * u x ^ 2) * ∑ x, (π x).toReal * u x ^ 2 := by
    calc (conductance P π * ∑ x, (π x).toReal * u x ^ 2) ^ 2
        ≤ ((1 / 2) * ∑ x, ∑ y, (π x).toReal * (P x y).toReal * |u x ^ 2 - u y ^ 2|) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (conductance_nonneg P π) hu_pos.le) hco 2
      _ ≤ 2 * P.dirichletForm π u * ∑ x, (π x).toReal * u x ^ 2 := hcs
      _ ≤ 2 * (P.spectralGap π * ∑ x, (π x).toReal * u x ^ 2) *
            ∑ x, (π x).toReal * u x ^ 2 := by nlinarith [hu_dir, hu_pos]
  have hdiv := le_of_mul_le_mul_right
    (show conductance P π ^ 2 * (∑ x, (π x).toReal * u x ^ 2) ^ 2 ≤
      (2 * P.spectralGap π) * (∑ x, (π x).toReal * u x ^ 2) ^ 2 by nlinarith [hsq_co])
    (sq_pos_of_pos hu_pos)
  linarith

/-- **Cheeger's Inequality (Alon–Milman)** (`thm:conductance`, `main.tex:807-812`):
for a lazy, reversible Markov chain `P` on a nontrivial finite state space with strictly positive
stationary distribution `π`, `Φ² / 2 ≤ δ(P) ≤ 2 Φ`. -/
theorem cheeger_inequality [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω] {P : MarkovChain Ω}
    {π : PMF Ω} (hlazy : IsLazy P) (hrev : P.IsReversible π) (hπ : ∀ x, π x ≠ 0) :
    conductance P π ^ 2 / 2 ≤ P.absSpectralGap π ∧ P.absSpectralGap π ≤ 2 * conductance P π := by
  rw [hlazy.absSpectralGap_eq_spectralGap hrev hπ]
  exact ⟨conductance_sq_div_two_le_spectralGap hrev hπ,
    spectralGap_le_two_mul_conductance hrev hπ⟩

/-! ### Canonical Paths and Congestion (`main.tex:815-845`) -/

/-- A family `Γ = {γ_{xy} : x, y ∈ Ω}` of canonical paths between every pair of states in `Ω`
(`main.tex:815-818`). Each path `path x y` is a nonempty list of vertices starting at `x` and
ending at `y`. -/
@[ext] structure CanonicalPaths (Ω : Type*) where
  /-- Canonical path `γ_{xy}` from `x` to `y`. -/
  path : Ω → Ω → List Ω
  /-- The path starts at `x`. -/
  head_eq : ∀ x y, (path x y).head? = some x
  /-- The path ends at `y`. -/
  last_eq : ∀ x y, (path x y).getLast? = some y

/-- Predicate that a directed edge `(u, v)` appears consecutively in a vertex list `l`. -/
@[expose] def usesDirEdge (u v : Ω) : List Ω → Prop
  | [] => False
  | [_] => False
  | a :: b :: t => (a = u ∧ b = v) ∨ usesDirEdge u v (b :: t)

/-- A two-vertex path `[u, v]` uses the directed edge `(u, v)`. -/
theorem usesDirEdge_pair (u v : Ω) : usesDirEdge u v [u, v] :=
  Or.inl ⟨rfl, rfl⟩

/-- Decidability of `usesDirEdge`. -/
instance instDecidableUsesDirEdge [DecidableEq Ω] (u v : Ω) : DecidablePred (usesDirEdge u v) :=
  fun l => by
    induction l with
    | nil => exact isFalse id
    | cons a t ih =>
      cases t with
      | nil => exact isFalse id
      | cons b r =>
        change Decidable ((a = u ∧ b = v) ∨ usesDirEdge u v (b :: r))
        exact instDecidableOr

/-- Predicate that an undirected edge `{u, v}` appears consecutively in a vertex list `l`
(matching `u, v ∈ γ_{xy}` in `main.tex:823, 942, 948`). -/
@[expose] def usesUndirEdge (u v : Ω) (l : List Ω) : Prop :=
  usesDirEdge u v l ∨ usesDirEdge v u l

/-- Decidability of `usesUndirEdge`. -/
instance instDecidableUsesUndirEdge [DecidableEq Ω] (u v : Ω) :
    DecidablePred (usesUndirEdge u v) :=
  fun l => by change Decidable (usesDirEdge u v l ∨ usesDirEdge v u l); infer_instance

/-- Every path starting in `S` and ending in `Sᶜ` crosses some directed edge `(u, v)` with
`u ∈ S` and `v ∈ Sᶜ`. -/
theorem exists_crossing_edge_of_path [Fintype Ω] [DecidableEq Ω] {S : Finset Ω} {l : List Ω}
    {x y : Ω} (hhead : l.head? = some x) (hlast : l.getLast? = some y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∈ Sᶜ, usesDirEdge u v l := by
  induction l generalizing x with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact absurd hx hy
    | cons b r =>
      by_cases hb : b ∈ S
      · obtain ⟨u, hu, v, hv, hedge⟩ := ih rfl (by simpa using hlast) hb
        exact ⟨u, hu, v, hv, Or.inr hedge⟩
      · exact ⟨a, hx, b, mem_compl.mpr hb, Or.inl ⟨rfl, rfl⟩⟩

/-- Edge congestion `ρ_{uv}(Γ)` for an edge `(u, v)` (`main.tex:822-824, 941-943`):
`(1 / (π_u P(u, v))) ∑_{x, y : {u, v} ∈ γ_{xy}} π_x π_y`, set to `0` on self-loops or
zero-capacity pairs. -/
noncomputable def edgeCongestion [Fintype Ω] [DecidableEq Ω] (P : MarkovChain Ω) (π : PMF Ω)
    (Γ : CanonicalPaths Ω) (u v : Ω) : ℝ :=
  if u ≠ v ∧ 0 < (π u).toReal * (P u v).toReal then
    (∑ x : Ω, ∑ y : Ω,
      if usesUndirEdge u v (Γ.path x y) then (π x).toReal * (π y).toReal else 0) /
      ((π u).toReal * (P u v).toReal)
  else 0

/-- Formula for `edgeCongestion`. -/
theorem edgeCongestion_eq [Fintype Ω] [DecidableEq Ω] (P : MarkovChain Ω) (π : PMF Ω)
    (Γ : CanonicalPaths Ω) (u v : Ω) :
    edgeCongestion P π Γ u v =
      if u ≠ v ∧ 0 < (π u).toReal * (P u v).toReal then
        (∑ x : Ω, ∑ y : Ω,
          if usesUndirEdge u v (Γ.path x y) then (π x).toReal * (π y).toReal else 0) /
          ((π u).toReal * (P u v).toReal)
      else 0 := by rfl

/-- `edgeCongestion` is non-negative. -/
theorem edgeCongestion_nonneg [Fintype Ω] [DecidableEq Ω] (P : MarkovChain Ω) (π : PMF Ω)
    (Γ : CanonicalPaths Ω) (u v : Ω) : 0 ≤ edgeCongestion P π Γ u v := by
  unfold edgeCongestion
  split_ifs with h
  · exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · exact le_rfl) h.2.le
  · exact le_rfl

/-- Maximum edge congestion `ρ(Γ) = max_{(u, v)} ρ_{uv}(Γ)` (`main.tex:822-825, 940-943`). -/
noncomputable def congestion [Fintype Ω] [DecidableEq Ω] (P : MarkovChain Ω) (π : PMF Ω)
    (Γ : CanonicalPaths Ω) : ℝ :=
  ⨆ p : Ω × Ω, edgeCongestion P π Γ p.1 p.2

/-- `congestion` is non-negative. -/
theorem congestion_nonneg [Fintype Ω] [DecidableEq Ω] (P : MarkovChain Ω) (π : PMF Ω)
    (Γ : CanonicalPaths Ω) : 0 ≤ congestion P π Γ :=
  Real.iSup_nonneg fun p => edgeCongestion_nonneg P π Γ p.1 p.2

/-- Every edge congestion is at most `congestion P π Γ`. -/
theorem edgeCongestion_le_congestion [Fintype Ω] [DecidableEq Ω] (P : MarkovChain Ω) (π : PMF Ω)
    (Γ : CanonicalPaths Ω) (u v : Ω) : edgeCongestion P π Γ u v ≤ congestion P π Γ := by
  unfold congestion
  exact le_ciSup (Set.finite_range (fun p : Ω × Ω => edgeCongestion P π Γ p.1 p.2)).bddAbove (u, v)

/-- `congestion P π Γ ≤ B` iff every non-self edge has `edgeCongestion ≤ B`. -/
theorem congestion_le_iff [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (P : MarkovChain Ω) (π : PMF Ω)
    (Γ : CanonicalPaths Ω) {B : ℝ} :
    congestion P π Γ ≤ B ↔ ∀ u v, edgeCongestion P π Γ u v ≤ B := by
  constructor
  · intro h u v; exact (edgeCongestion_le_congestion P π Γ u v).trans h
  · intro h; unfold congestion; exact ciSup_le fun p => h p.1 p.2

/-- Every canonical path in `Γ` traverses only positive-probability edges of `P`. -/
def CanonicalPaths.IsSupportedOn (Γ : CanonicalPaths Ω) (P : MarkovChain Ω) : Prop :=
  ∀ x y u v, usesDirEdge u v (Γ.path x y) → u ≠ v → 0 < P u v

/-- Characterization of `CanonicalPaths.IsSupportedOn`. -/
theorem CanonicalPaths.isSupportedOn_iff {Γ : CanonicalPaths Ω} {P : MarkovChain Ω} :
    Γ.IsSupportedOn P ↔ ∀ x y u v, usesDirEdge u v (Γ.path x y) → u ≠ v → 0 < P u v :=
  Iff.rfl

/-- **Congestion Lower Bound on Conductance** (`thm:congestion`, `main.tex:830-836`):
for any reversible Markov chain `P` and canonical path family `Γ` supported on `P`,
`Φ ≥ 1 / (2 ρ(Γ))` (assuming `0 < ρ(Γ)`). -/
theorem conductance_ge_inv_two_congestion [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω]
    {P : MarkovChain Ω} {π : PMF Ω} (hπ : ∀ x, π x ≠ 0) {Γ : CanonicalPaths Ω}
    (hsupp : Γ.IsSupportedOn P) (hρ : 0 < congestion P π Γ) :
    1 / (2 * congestion P π Γ) ≤ conductance P π := by
  rw [le_conductance_iff hπ]
  intro S hpos hhalf
  have hcompl_ge : (1 / 2 : ℝ) ≤ piMass π Sᶜ := by linarith [piMass_add_compl π S]
  have hprod : piMass π S * piMass π Sᶜ ≤ congestion P π Γ * ergodicFlow P π S Sᶜ := by
    calc piMass π S * piMass π Sᶜ
        = ∑ x ∈ S, ∑ y ∈ Sᶜ, (π x).toReal * (π y).toReal := by
          unfold piMass; rw [sum_mul]; exact sum_congr rfl fun x _ => by rw [mul_sum]
      _ ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, ∑ u ∈ S, ∑ v ∈ Sᶜ,
              if usesDirEdge u v (Γ.path x y) then (π x).toReal * (π y).toReal else 0 := by
          refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
          obtain ⟨u, hu, v, hv, hedge⟩ :=
            exists_crossing_edge_of_path (Γ.head_eq x y) (Γ.last_eq x y) hx (mem_compl.mp hy)
          have hnn : ∀ a ∈ S, ∀ b ∈ Sᶜ,
              0 ≤ (if usesDirEdge a b (Γ.path x y) then (π x).toReal * (π y).toReal else 0) :=
            fun _ _ _ _ => by split_ifs <;> positivity
          have h1 : (π x).toReal * (π y).toReal ≤
              ∑ b ∈ Sᶜ, if usesDirEdge u b (Γ.path x y) then (π x).toReal * (π y).toReal else 0 :=
            le_trans (by simp [hedge]) (single_le_sum (fun b hb => hnn u hu b hb) hv)
          exact h1.trans (single_le_sum
            (fun a ha => sum_nonneg fun b hb => hnn a ha b hb) hu)
      _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ x ∈ S, ∑ y ∈ Sᶜ,
              if usesDirEdge u v (Γ.path x y) then (π x).toReal * (π y).toReal else 0 := by
          calc _ = ∑ x ∈ S, ∑ u ∈ S, ∑ y ∈ Sᶜ, ∑ v ∈ Sᶜ,
                    if usesDirEdge u v (Γ.path x y) then (π x).toReal * (π y).toReal else 0 :=
                  sum_congr rfl fun _ _ => sum_comm
            _ = ∑ u ∈ S, ∑ x ∈ S, ∑ y ∈ Sᶜ, ∑ v ∈ Sᶜ,
                    if usesDirEdge u v (Γ.path x y) then (π x).toReal * (π y).toReal else 0 :=
                  sum_comm
            _ = ∑ u ∈ S, ∑ x ∈ S, ∑ v ∈ Sᶜ, ∑ y ∈ Sᶜ,
                    if usesDirEdge u v (Γ.path x y) then (π x).toReal * (π y).toReal else 0 :=
                  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
            _ = _ := sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ,
            congestion P π Γ * ((π u).toReal * (P u v).toReal) := by
          refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
          have huv : u ≠ v := fun heq => mem_compl.mp hv (heq ▸ hu)
          by_cases hcap : 0 < (π u).toReal * (P u v).toReal
          · have hsub : ∑ x ∈ S, ∑ y ∈ Sᶜ,
                (if usesDirEdge u v (Γ.path x y) then (π x).toReal * (π y).toReal else 0) ≤
                ∑ x : Ω, ∑ y : Ω,
                (if usesUndirEdge u v (Γ.path x y) then (π x).toReal * (π y).toReal else 0) := by
              refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ =>
                sum_nonneg fun _ _ => by split_ifs <;> positivity).trans ?_
              refine sum_le_sum fun x _ =>
                (sum_le_sum_of_subset_of_nonneg (subset_univ Sᶜ) fun _ _ _ => by
                  split_ifs <;> positivity).trans ?_
              refine sum_le_sum fun y _ => ?_
              by_cases hd : usesDirEdge u v (Γ.path x y)
              · simp [hd, usesUndirEdge]
              · simp only [hd, ↓reduceIte]; split_ifs <;> positivity
            have hedge_le : edgeCongestion P π Γ u v ≤ congestion P π Γ :=
              edgeCongestion_le_congestion P π Γ u v
            unfold edgeCongestion at hedge_le
            split_ifs at hedge_le with h
            · exact hsub.trans ((div_le_iff₀ hcap).mp hedge_le)
            · exact absurd ⟨huv, hcap⟩ h
          · have hzero : ∀ x ∈ S, ∀ y ∈ Sᶜ, ¬ usesDirEdge u v (Γ.path x y) := by
              intro x _ y _ hd
              exact hcap (mul_pos (ENNReal.toReal_pos (hπ u) (π.apply_ne_top u))
                (ENNReal.toReal_pos (hsupp x y u v hd huv).ne' ((P u).apply_ne_top v)))
            have hsum0 : ∑ x ∈ S, ∑ y ∈ Sᶜ,
                (if usesDirEdge u v (Γ.path x y) then (π x).toReal * (π y).toReal else 0) = 0 :=
              sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [hzero x hx y hy]
            rw [hsum0]
            exact mul_nonneg hρ.le (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = congestion P π Γ * ergodicFlow P π S Sᶜ := by
          unfold ergodicFlow; rw [mul_sum]; exact sum_congr rfl fun u _ => by rw [mul_sum]
  have h1 : piMass π S / 2 ≤ congestion P π Γ * ergodicFlow P π S Sᶜ := by
    nlinarith [hcompl_ge, hpos]
  rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  linarith

/-- **Eigenvalue Gap Bound via Congestion** (`thm:eigenvalue_gap`, `main.tex:840-845`):
for a lazy, reversible Markov chain `P` and canonical path family `Γ` supported on `P`,
`δ(P) ≥ 1 / (8 ρ(Γ)²)`. -/
theorem spectralGap_ge_inv_eight_congestion_sq [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω]
    {P : MarkovChain Ω} {π : PMF Ω} (hlazy : IsLazy P) (hrev : P.IsReversible π)
    (hπ : ∀ x, π x ≠ 0) {Γ : CanonicalPaths Ω} (hsupp : Γ.IsSupportedOn P)
    (hρ : 0 < congestion P π Γ) :
    1 / (8 * congestion P π Γ ^ 2) ≤ P.absSpectralGap π := by
  have hcheeg := (cheeger_inequality hlazy hrev hπ).1
  have hcong := conductance_ge_inv_two_congestion hπ hsupp hρ
  have hsq : (1 / (2 * congestion P π Γ)) ^ 2 ≤ conductance P π ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcong 2
  have hdiv : (1 / (2 * congestion P π Γ)) ^ 2 / 2 = 1 / (8 * congestion P π Γ ^ 2) := by
    field_simp [hρ.ne']; ring
  linarith

end ConductanceAndCongestion

/-! ### Classical Search via Random Walk (Section 3.4, Algorithm 1 & `thm:c_search`) -/

section ClassicalRandomWalkSearch

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Unnormalized survival vector after `r` checks spaced by `t₁` walk steps in Algorithm 1
(`code:c_search`, `main.tex:318-332`): `surviveVec P π M t₁ r x` is the probability of being at
state `x ∈ Mᶜ` after `r` unsuccessful checks (so the initial check is `r = 1`). -/
noncomputable def surviveVec (P : MarkovChain Ω) (π : PMF Ω) (M : Finset Ω) (t₁ : ℕ) :
    ℕ → Ω → ℝ
  | 0 => fun x => (π x).toReal
  | r + 1 => fun x =>
      if x ∈ M then 0
      else ∑ y, (if y ∈ M then 0 else surviveVec P π M t₁ r y) * ((P ^ t₁) y x).toReal

/-- Miss probability of Classical Search via Random Walk (`code:c_search`, `main.tex:318-332`)
after `t₂` checks (starting from `π`, stepping `t₁` times between checks). -/
noncomputable def classicalSearchMissProb (P : MarkovChain Ω) (π : PMF Ω) (M : Finset Ω)
    (t₁ t₂ : ℕ) : ℝ :=
  ∑ x, if x ∈ M then 0 else surviveVec P π M t₁ t₂ x

/-- For a reversible chain `P`, the `ℓ²(π⁻¹)`-norm-squared of the survival vector contracts by
`1 - (1 - λ_*^{2 t₁}) * π(M)` at each check step (spectral expander-hitting bound). -/
private theorem surviveVec_l2_contraction {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) (hπ : ∀ x, π x ≠ 0) (M : Finset Ω) (t₁ : ℕ)
    (v : Ω → ℝ) (hv_supp : ∀ x ∈ M, v x = 0) :
    let Q := P ^ t₁
    let w : Ω → ℝ := fun x => if x ∈ M then 0 else ∑ y, v y * (Q y x).toReal
    ∑ x, w x ^ 2 / (π x).toReal ≤
      (1 - (1 - P.spectralContraction π ^ (2 * t₁)) * piMass π M) *
        ∑ x, v x ^ 2 / (π x).toReal := by
  intro Q w
  let f : Ω → ℝ := fun x => v x / (π x).toReal
  have hQrev : Q.IsReversible π := hrev.pow t₁
  have hw_eq : ∀ x, w x = if x ∈ M then 0 else (π x).toReal * Q.stepOp f x := by
    intro x
    simp only [w]
    split_ifs with hx
    · rfl
    · rw [stepOp_apply, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have hπy : 0 < (π y).toReal := ENNReal.toReal_pos (hπ y) (π.apply_ne_top y)
      calc v y * (Q y x).toReal
          = (v y / (π y).toReal) * ((π y).toReal * (Q y x).toReal) := by
            field_simp [hπy.ne']
        _ = f y * ((π x).toReal * (Q x y).toReal) := by rw [hQrev.toReal_mul_eq y x]
        _ = (π x).toReal * ((Q x y).toReal * f y) := by ring
  have hnorm_v : ∑ x, v x ^ 2 / (π x).toReal = ∑ x, (π x).toReal * f x ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    have hπx : 0 < (π x).toReal := ENNReal.toReal_pos (hπ x) (π.apply_ne_top x)
    simp only [f]; field_simp [hπx.ne']
  have hnorm_w : ∑ x, w x ^ 2 / (π x).toReal ≤ ∑ x, (π x).toReal * Q.stepOp f x ^ 2 := by
    refine sum_le_sum fun x _ => ?_
    have hπx : 0 < (π x).toReal := ENNReal.toReal_pos (hπ x) (π.apply_ne_top x)
    rw [hw_eq x]
    split_ifs
    · rw [zero_pow (by norm_num), zero_div]; positivity
    · apply le_of_eq; field_simp [hπx.ne']
  rw [hnorm_v]
  set μ : ℝ := ∑ x, (π x).toReal * f x
  have hμ_sq : μ ^ 2 ≤ (1 - piMass π M) * ∑ x, (π x).toReal * f x ^ 2 := by
    have h1 : μ = ∑ x ∈ Mᶜ, (Real.sqrt (π x).toReal) * (Real.sqrt (π x).toReal * f x) := by
      change ∑ x, (π x).toReal * f x = _
      rw [← sum_add_sum_compl M,
        sum_eq_zero (fun x hx => by simp [f, hv_supp x hx]), zero_add]
      exact sum_congr rfl fun x _ => by rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hcs := sum_mul_sq_le_sq_mul_sq Mᶜ
      (fun x => Real.sqrt (π x).toReal) (fun x => Real.sqrt (π x).toReal * f x)
    rw [← h1] at hcs
    have hs1 : ∑ x ∈ Mᶜ, Real.sqrt (π x).toReal ^ 2 = 1 - piMass π M := by
      calc ∑ x ∈ Mᶜ, Real.sqrt (π x).toReal ^ 2
          = ∑ x ∈ Mᶜ, (π x).toReal := sum_congr rfl fun x _ => Real.sq_sqrt ENNReal.toReal_nonneg
        _ = 1 - piMass π M := by change piMass π Mᶜ = _; linarith [piMass_add_compl π M]
    have hs2 : ∑ x ∈ Mᶜ, (Real.sqrt (π x).toReal * f x) ^ 2 ≤ ∑ x, (π x).toReal * f x ^ 2 :=
      (sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]).trans_le
        (sum_le_sum_of_subset_of_nonneg (subset_univ Mᶜ) fun _ _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    rw [hs1] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hs2
      (by linarith [piMass_add_compl π M, piMass_nonneg π Mᶜ]))
  set g : Ω → ℝ := fun x => f x - μ
  have hg_mean : ∑ x, (π x).toReal * g x = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul]
    change μ - piMass π univ * μ = 0; rw [piMass_univ, one_mul, sub_self]
  have hQf : ∀ x, Q.stepOp f x = μ + Q.stepOp g x := fun x => by
    have := Q.stepOp_sub_const f μ x; change Q.stepOp g x = Q.stepOp f x - μ at this; linarith
  have hQg_mean : ∑ x, (π x).toReal * Q.stepOp g x = 0 := by
    rw [hQrev.isStationary.sum_mul_stepOp, hg_mean]
  have hQ_pyth : ∑ x, (π x).toReal * Q.stepOp f x ^ 2 =
      μ ^ 2 + ∑ x, (π x).toReal * Q.stepOp g x ^ 2 := by
    have hexp : ∑ x, (π x).toReal * Q.stepOp f x ^ 2 =
        μ ^ 2 * piMass π univ + 2 * μ * (∑ x, (π x).toReal * Q.stepOp g x) +
          ∑ x, (π x).toReal * Q.stepOp g x ^ 2 := by
      unfold piMass; rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [hQf x]; ring
    rw [hexp, piMass_univ, hQg_mean]; ring
  have hQ_g_sq : ∑ x, (π x).toReal * Q.stepOp g x ^ 2 ≤
      P.spectralContraction π ^ (2 * t₁) * ∑ x, (π x).toReal * g x ^ 2 :=
    hrev.isStationary.sum_mul_stepOp_pow_sq_le hg_mean t₁
  have hpyth : ∑ x, (π x).toReal * g x ^ 2 = (∑ x, (π x).toReal * f x ^ 2) - μ ^ 2 := by
    have hexp : ∑ x, (π x).toReal * (f x - μ) ^ 2 =
        (∑ x, (π x).toReal * f x ^ 2) - 2 * μ * (∑ x, (π x).toReal * f x) +
          μ ^ 2 * ∑ x, (π x).toReal := by
      calc ∑ x, (π x).toReal * (f x - μ) ^ 2
          = ∑ x, ((π x).toReal * f x ^ 2 - 2 * μ * ((π x).toReal * f x) +
              μ ^ 2 * (π x).toReal) := sum_congr rfl fun x _ => by ring
        _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    have h1 : ∑ x, (π x).toReal = 1 := piMass_univ π
    change ∑ x, (π x).toReal * (f x - μ) ^ 2 = _
    rw [hexp, h1]; change _ - 2 * μ * μ + _ = _; ring
  have hlam_le : P.spectralContraction π ^ (2 * t₁) ≤ 1 :=
    pow_le_one₀ (P.spectralContraction_nonneg π) hrev.isStationary.spectralContraction_le_one
  refine hnorm_w.trans ?_
  rw [hQ_pyth]
  nlinarith [hQ_g_sq, hpyth, hμ_sq, hlam_le]

/-- **Classical Search via Random Walk** (`thm:c_search`, `main.tex:309-317`):
for a reversible finite Markov chain `P` with strictly positive stationary distribution `π`,
spectral gap `δ = P.absSpectralGap π > 0`, and marked set `M` with `π(M) ≥ ε > 0`, setting
`t₁ = ⌈Real.log 2 / δ⌉₊` and `t₂ = ⌈4 * Real.log (1 / η) / ε⌉₊` (for any error tolerance
`0 < η ≤ 1`) guarantees that Algorithm 1 (`code:c_search`) misses `M` with probability at most
`η`, incurring setup `1`, `t₂ * t₁ = O(1 / (ε δ))` walk updates, and `t₂ = O(1 / ε)` checks. -/
theorem classical_search_via_random_walk {P : MarkovChain Ω} {π : PMF Ω}
    (hrev : P.IsReversible π) (hπ : ∀ x, π x ≠ 0) (M : Finset Ω)
    {ε η : ℝ} (hε : 0 < ε) (hM : ε ≤ piMass π M) (hgap : 0 < P.absSpectralGap π)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    let t₁ := ⌈Real.log 2 / P.absSpectralGap π⌉₊
    let t₂ := ⌈4 * Real.log (1 / η) / ε⌉₊
    classicalSearchMissProb P π M t₁ t₂ ≤ η ∧
      (t₁ : ℝ) ≤ Real.log 2 / P.absSpectralGap π + 1 ∧
      (t₂ : ℝ) ≤ 4 * Real.log (1 / η) / ε + 1 := by
  intro t₁ t₂
  set δ := P.absSpectralGap π
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht1_le : (t₁ : ℝ) ≤ Real.log 2 / δ + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hlog2_pos.le hgap.le)).le
  have hlogη_nn : 0 ≤ Real.log (1 / η) :=
    Real.log_nonneg ((one_le_div hη).mpr hη1)
  have ht2_le : (t₂ : ℝ) ≤ 4 * Real.log (1 / η) / ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨?_, ht1_le, ht2_le⟩
  -- Step 1: Bound `λ_*^{2 t₁} ≤ 1 / 4`, hence contraction factor `c := 1 - (3/4) ε ≤ 1 - ε / 2`.
  have hlam_pow : P.spectralContraction π ^ (2 * t₁) ≤ 1 / 4 := by
    have h1 : P.spectralContraction π = 1 - δ := by
      rw [← one_sub_absSpectralGap]
    have ht1_ge : Real.log 2 / δ ≤ (t₁ : ℝ) := Nat.le_ceil _
    have hδt : Real.log 2 ≤ δ * (t₁ : ℝ) := by linarith [(div_le_iff₀ hgap).mp ht1_ge]
    have hexp : P.spectralContraction π ^ (2 * t₁) ≤ Real.exp (-(2 * δ * (t₁ : ℝ))) := by
      rw [h1, show -(2 * δ * (t₁ : ℝ)) = (2 * t₁ : ℕ) * (-δ) by push_cast; ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith [P.spectralContraction_nonneg π, h1])
        (by linarith [Real.add_one_le_exp (-δ)]) (2 * t₁)
    have h2 : Real.exp (-(2 * δ * (t₁ : ℝ))) ≤ Real.exp (-(2 * Real.log 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
      rw [Real.exp_neg, show 2 * Real.log 2 = Real.log (2 ^ (2 : ℕ)) by rw [Real.log_pow]; ring,
        Real.exp_log (by norm_num)]
      norm_num
    exact hexp.trans (h2.trans_eq h3)
  set c : ℝ := 1 - (1 - P.spectralContraction π ^ (2 * t₁)) * piMass π M
  have hc_nn : 0 ≤ c := by
    have hlam0 : 0 ≤ P.spectralContraction π ^ (2 * t₁) :=
      pow_nonneg (P.spectralContraction_nonneg π) _
    have hpi1 : piMass π M ≤ 1 := by linarith [piMass_add_compl π M, piMass_nonneg π Mᶜ]
    nlinarith
  have hc_le : c ≤ 1 - ε / 2 := by
    have hpi0 : 0 ≤ piMass π M := piMass_nonneg π M
    nlinarith
  -- Step 2: Inductively bound `∑ (if x ∈ M then 0 else surviveVec r x)^2 / π x ≤ c^r`.
  have hrec : ∀ r : ℕ,
      ∑ x, (if x ∈ M then 0 else surviveVec P π M t₁ r x) ^ 2 / (π x).toReal ≤ c ^ r := by
    intro r
    induction r with
    | zero =>
      rw [pow_zero]
      calc ∑ x, (if x ∈ M then 0 else (π x).toReal) ^ 2 / (π x).toReal
          ≤ ∑ x, (π x).toReal ^ 2 / (π x).toReal := sum_le_sum fun x _ => by
            split_ifs
            · rw [zero_pow (by norm_num), zero_div]; positivity
            · exact le_rfl
        _ = ∑ x, (π x).toReal := sum_congr rfl fun x _ => by
            have hπx : 0 < (π x).toReal := ENNReal.toReal_pos (hπ x) (π.apply_ne_top x)
            field_simp [hπx.ne']
        _ = 1 := piMass_univ π
    | succ r ih =>
      have hsupp : ∀ x ∈ M, (if x ∈ M then 0 else surviveVec P π M t₁ r x) = 0 :=
        fun x hx => by simp [hx]
      have hstep := surviveVec_l2_contraction hrev hπ M t₁
        (fun x => if x ∈ M then 0 else surviveVec P π M t₁ r x) hsupp
      have hsame : ∀ x, (if x ∈ M then 0 else surviveVec P π M t₁ (r + 1) x) =
          if x ∈ M then 0 else ∑ y, (if y ∈ M then 0 else surviveVec P π M t₁ r y) *
            ((P ^ t₁) y x).toReal := by
        intro x; simp only [surviveVec]; split_ifs <;> rfl
      simp_rw [hsame]
      calc ∑ x, (if x ∈ M then 0 else ∑ y, (if y ∈ M then 0 else surviveVec P π M t₁ r y) *
              ((P ^ t₁) y x).toReal) ^ 2 / (π x).toReal
          ≤ c * ∑ x, (if x ∈ M then 0 else surviveVec P π M t₁ r x) ^ 2 / (π x).toReal := hstep
        _ ≤ c * c ^ r := mul_le_mul_of_nonneg_left ih hc_nn
        _ = c ^ (r + 1) := by rw [pow_succ']
  -- Step 3: Cauchy-Schwarz from `ℓ²(π⁻¹)` to `ℓ¹` gives `missProb ≤ √(c^{t₂}) ≤ η`.
  have hmiss_nn : 0 ≤ classicalSearchMissProb P π M t₁ t₂ := by
    have hnn : ∀ r x, 0 ≤ surviveVec P π M t₁ r x := fun r => by
      induction r with
      | zero => intro x; exact ENNReal.toReal_nonneg
      | succ r ih =>
        intro x; simp only [surviveVec]; split_ifs
        · exact le_rfl
        · exact sum_nonneg fun y _ =>
            mul_nonneg (by split_ifs <;> [exact le_rfl; exact ih y]) ENNReal.toReal_nonneg
    exact sum_nonneg fun x _ => by split_ifs <;> [exact le_rfl; exact hnn t₂ x]
  have hcs : classicalSearchMissProb P π M t₁ t₂ ^ 2 ≤ c ^ t₂ := by
    unfold classicalSearchMissProb
    let a : Ω → ℝ := fun x => Real.sqrt (π x).toReal
    let b : Ω → ℝ := fun x =>
      (if x ∈ M then 0 else surviveVec P π M t₁ t₂ x) / Real.sqrt (π x).toReal
    have hab : ∑ x, (if x ∈ M then 0 else surviveVec P π M t₁ t₂ x) = ∑ x, a x * b x :=
      sum_congr rfl fun x _ => by
        have hπx : 0 < Real.sqrt (π x).toReal :=
          Real.sqrt_pos.mpr (ENNReal.toReal_pos (hπ x) (π.apply_ne_top x))
        simp only [a, b]; field_simp [hπx.ne']
    have hraw := sum_mul_sq_le_sq_mul_sq univ a b
    rw [← hab] at hraw
    have ha2 : ∑ x, a x ^ 2 = 1 :=
      (sum_congr rfl fun x _ => Real.sq_sqrt ENNReal.toReal_nonneg).trans (piMass_univ π)
    have hb2 : ∑ x, b x ^ 2 =
        ∑ x, (if x ∈ M then 0 else surviveVec P π M t₁ t₂ x) ^ 2 / (π x).toReal :=
      sum_congr rfl fun x _ => by simp only [b, div_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [ha2, one_mul, hb2] at hraw
    exact hraw.trans (hrec t₂)
  have hpow_exp : c ^ t₂ ≤ η ^ 2 := by
    have h1 : c ^ t₂ ≤ Real.exp (-(ε / 2) * (t₂ : ℝ)) := by
      rw [show -(ε / 2) * (t₂ : ℝ) = (t₂ : ℕ) * (-(ε / 2)) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ hc_nn (hc_le.trans (by linarith [Real.add_one_le_exp (-(ε / 2))])) t₂
    have ht2_ge : 4 * Real.log (1 / η) / ε ≤ (t₂ : ℝ) := Nat.le_ceil _
    have hmul : 4 * Real.log (1 / η) ≤ ε * (t₂ : ℝ) := by linarith [(div_le_iff₀ hε).mp ht2_ge]
    have h2 : Real.exp (-(ε / 2) * (t₂ : ℝ)) ≤ Real.exp (-(2 * Real.log (1 / η))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(2 * Real.log (1 / η))) = η ^ 2 := by
      rw [Real.exp_neg, show 2 * Real.log (1 / η) = Real.log ((1 / η) ^ (2 : ℕ)) by
            rw [Real.log_pow]; ring, Real.exp_log (by positivity), one_div, inv_pow, inv_inv]
    exact h1.trans (h2.trans_eq h3)
  exact le_of_sq_le_sq (hcs.trans hpow_exp) hη.le

end ClassicalRandomWalkSearch

end Papers.arxiv_2510_15529
