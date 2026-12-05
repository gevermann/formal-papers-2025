module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya, "Random
   Restrictions of Bounded Low Degree Polynomials Are Juntas", lipics-itcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.Data.BitString.Flip
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Random Restrictions of Bounded Low Degree Polynomials

Common definitions and foundational Fourier/restriction/junta/sensitivity identities for
`Papers.lipics-itcs-2025-17` ("Random Restrictions of Bounded Low Degree Polynomials Are Juntas"):

* `restrictFun`: restriction `f_ρ` of `f : (ι → Bool) → ℝ` given alive set `S` and fixed bits `y`.
* `liveSet`: subset `{i | s i = true}` determined by a coordinate mask `s : ι → Bool`.
* `juntaApprox`: average of `f` over coordinates outside `J`, the optimal `L²` approximation on `J`.
* `IsApproxJunta`: `(ε, l)`-junta approximability by a `[0, 1]`-valued `J`-junta with `|J| ≤ l`.
* `realBlockSensitivityAt`, `realBlockSensitivity`: real-valued block sensitivity `bs(f, x)` and
  `bs(f)`.
* `HasSensitiveBlock`: `(r, ε)`-sensitivity of an input `x`.
-/

namespace Papers.lipics_itcs_2025_17

open Cslib.BitString Finset
open scoped BigOperators

public section

section CoreDefs

variable {ι : Type*}

/-- Restriction `f_ρ` of `f` to alive coordinates `S`, fixing coordinates outside `S` to `y`. -/
@[expose] public def restrictFun [DecidableEq ι] (f : (ι → Bool) → ℝ) (S : Finset ι)
    (y x : ι → Bool) : ℝ :=
  f (S.piecewise x y)

/-- The set of alive coordinates selected by a Boolean mask `s : ι → Bool`. -/
@[expose] public def liveSet [Fintype ι] (s : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => s i = true

/-- Averaging `f` over the coordinates outside `J`, yielding a function depending only on `J`. -/
@[expose] public noncomputable def juntaApprox [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (J : Finset ι) (x : ι → Bool) : ℝ :=
  𝔼 z, f (J.piecewise x z)

/-- `f` is an `(ε, l)`-junta if there exists a `[0, 1]`-valued function `u` depending on at most
`l` coordinates with `𝔼[(f - u)²] ≤ ε`. -/
@[expose] public def IsApproxJunta [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ)
    (ε l : ℝ) : Prop :=
  ∃ (J : Finset ι) (u : (ι → Bool) → ℝ),
    (#J : ℝ) ≤ l ∧ DependsOn u (J : Set ι) ∧
      (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) ∧ 𝔼 x, (f x - u x) ^ 2 ≤ ε

/-- An input `x` is `(r, ε)`-sensitive for `f` if flipping at most `r` coordinates changes `f`
by at least `ε`. -/
@[expose] public def HasSensitiveBlock [DecidableEq ι] (f : (ι → Bool) → ℝ) (r : ℕ) (ε : ℝ)
    (x : ι → Bool) : Prop :=
  ∃ B : Finset ι, #B ≤ r ∧ ε ≤ |f x - f (flipOn B x)|

/-- The real block sensitivity `bs(f, x)` at an input `x`: the maximum of `∑ |f(x) - f(x^{(B)})|`
over families of pairwise disjoint coordinate blocks `B`. -/
@[expose] public noncomputable def realBlockSensitivityAt [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  let fam : Finset (Finset (Finset ι)) :=
    @Finset.filter _ (fun F : Finset (Finset ι) => (F : Set (Finset ι)).PairwiseDisjoint id)
      (Classical.decPred _) Finset.univ
  have hne : fam.Nonempty := ⟨∅, by simp [fam]⟩
  (fam.image fun F => ∑ B ∈ F, |f x - f (flipOn B x)|).max' (hne.image _)

/-- The real block sensitivity `bs(f) = max_x bs(f, x)`. -/
@[expose] public noncomputable def realBlockSensitivity [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : ℝ :=
  (Finset.univ.image fun x => realBlockSensitivityAt f x).max'
    (Finset.univ_nonempty.image _)

end CoreDefs

/-! ### Basic properties of `liveSet` and `restrictFun` -/

public theorem restrictFun_apply {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ)
    (S : Finset ι) (y x : ι → Bool) :
    restrictFun f S y x = f (S.piecewise x y) :=
  rfl

@[simp] public theorem mem_liveSet {ι : Type*} [Fintype ι] {s : ι → Bool} {i : ι} :
    i ∈ liveSet s ↔ s i = true := by
  simp [liveSet]

public theorem restrictFun_mem_Icc {ι : Type*} [DecidableEq ι] {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (S : Finset ι) (y x : ι → Bool) :
    restrictFun f S y x ∈ Set.Icc (0 : ℝ) 1 :=
  hf (S.piecewise x y)

public theorem restrictFun_mem_lowDegree {ι : Type*} [DecidableEq ι] {d : ℕ}
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι d) (S : Finset ι) (y : ι → Bool) :
    restrictFun f S y ∈ lowDegree ℝ ι d := by
  refine comp_mem_lowDegree (φ := fun x => S.piecewise x y) (fun i => ?_) hf
  by_cases hi : i ∈ S
  · convert bitVal_mem_lowDegree (R := ℝ) i using 1
    funext x
    simp [Finset.piecewise, hi]
  · convert const_mem_lowDegree (R := ℝ) 1 (bitVal ℝ (y i)) using 1
    funext x
    simp [Finset.piecewise, hi]

section FourierProps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public theorem fourierCoeff_restrictFun (f : (ι → Bool) → ℝ) (S : Finset ι) (y : ι → Bool)
    (T : Finset ι) :
    fourierCoeff (restrictFun f S y) T =
      ∑ U with U ∩ S = T, fourierCoeff f U * chi ℝ (U \ S) y :=
  fourierCoeff_piecewise f S y T

public theorem fourierCoeff_restrictFun_eq_zero_of_not_subset (f : (ι → Bool) → ℝ)
    (S : Finset ι) (y : ι → Bool) {T : Finset ι} (hT : ¬ T ⊆ S) :
    fourierCoeff (restrictFun f S y) T = 0 := by
  rw [fourierCoeff_restrictFun]
  refine Finset.sum_eq_zero fun U hU => ?_
  exfalso
  rw [Finset.mem_filter] at hU
  exact hT (hU.2 ▸ Finset.inter_subset_right)

public theorem expect_fourierCoeff_restrictFun_sq (f : (ι → Bool) → ℝ) (S T : Finset ι) :
    𝔼 y, fourierCoeff (restrictFun f S y) T ^ 2 =
      ∑ U with U ∩ S = T, fourierCoeff f U ^ 2 :=
  expect_fourierCoeff_piecewise_sq f S T

public theorem expect_sum_fourierCoeff_restrictFun_sq (f : (ι → Bool) → ℝ) (S : Finset ι)
    (m : ℕ) :
    𝔼 y, ∑ T with m ≤ #T, fourierCoeff (restrictFun f S y) T ^ 2 =
      ∑ U with m ≤ #(U ∩ S), fourierCoeff f U ^ 2 :=
  expect_sum_fourierCoeff_piecewise_sq f S m

public theorem expect_variance_restrictFun (f : (ι → Bool) → ℝ) (S : Finset ι) :
    𝔼 y, (𝔼 x, (restrictFun f S y x - 𝔼 x', restrictFun f S y x') ^ 2) =
      ∑ U with ¬ Disjoint U S, fourierCoeff f U ^ 2 := by
  have h1 (y : ι → Bool) :
      𝔼 x, (restrictFun f S y x - 𝔼 x', restrictFun f S y x') ^ 2 =
        ∑ T with 1 ≤ #T, fourierCoeff (restrictFun f S y) T ^ 2 := by
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
    refine Finset.sum_congr (Finset.ext fun T => ?_) fun _ _ => rfl
    simp [Finset.nonempty_iff_ne_empty]
  simp_rw [h1]
  rw [expect_sum_fourierCoeff_restrictFun_sq]
  refine Finset.sum_congr (Finset.ext fun U => ?_) fun _ _ => rfl
  simp [Finset.nonempty_iff_ne_empty, Finset.not_disjoint_iff_nonempty_inter]

public theorem influence_restrictFun_eq_zero_of_notMem (f : (ι → Bool) → ℝ) (S : Finset ι)
    (y : ι → Bool) {j : ι} (hj : j ∉ S) :
    influence j (restrictFun f S y) = 0 := by
  rw [influence_eq_sum_fourierCoeff_sq]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hjT : ¬ T ⊆ S := fun hTS => hj (hTS (Finset.mem_filter.1 hT).2)
  rw [fourierCoeff_restrictFun_eq_zero_of_not_subset f S y hjT, zero_pow two_ne_zero]

public theorem expect_influence_restrictFun (f : (ι → Bool) → ℝ) (S : Finset ι) (j : ι) :
    𝔼 y, influence j (restrictFun f S y) = if j ∈ S then influence j f else 0 := by
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte, influence_eq_sum_fourierCoeff_sq, expect_sum_comm,
      expect_fourierCoeff_restrictFun_sq]
    have hsplit :
        ∑ T with j ∈ T, ∑ U with U ∩ S = T, fourierCoeff f U ^ 2 =
          ∑ T, ∑ U, if j ∈ T ∧ U ∩ S = T then fourierCoeff f U ^ 2 else 0 := by
      simp only [Finset.sum_filter, ite_and]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs with hT
      · rfl
      · simp
    rw [hsplit, Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : j ∈ U
    · have hjUS : j ∈ U ∩ S := Finset.mem_inter.2 ⟨hU, hj⟩
      rw [Finset.sum_eq_single_of_mem (U ∩ S) (Finset.mem_univ _)]
      · simp [hU, hjUS]
      · intro T _ hT
        simp [hT.symm]
    · have hjUS : j ∉ U ∩ S := fun h => hU (Finset.mem_inter.1 h).1
      rw [ite_eq_right (fun h => (hU h).elim)]
      refine Finset.sum_eq_zero fun T _ => ?_
      split_ifs with hcond
      · exfalso
        exact hjUS (hcond.2 ▸ hcond.1)
      · rfl
  · simp only [hj, ↓reduceIte]
    exact Finset.expect_eq_zero fun y _ => influence_restrictFun_eq_zero_of_notMem f S y hj

public theorem expect_influence_restrictFun_le (f : (ι → Bool) → ℝ) (S : Finset ι) (j : ι) :
    𝔼 y, influence j (restrictFun f S y) ≤ influence j f := by
  rw [expect_influence_restrictFun]
  split_ifs
  · exact le_rfl
  · exact influence_nonneg j f

public theorem totalInfluence_le_mul_variance_of_mem_lowDegree {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι d) :
    totalInfluence f ≤ d * 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, expect_sub_expect_sq_eq_sum_fourierCoeff_sq,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S = ∅
  · subst hS
    simp
  · simp only [ne_eq, hS, not_false_eq_true, ↓reduceIte]
    by_cases hSd : #S ≤ d
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSd) (sq_nonneg _)
    · rw [fourierCoeff_eq_zero_of_mem_lowDegree hf (not_le.1 hSd)]
      simp

/-! ### Basic properties of `juntaApprox` and Remark 25 -/

public theorem juntaApprox_apply (f : (ι → Bool) → ℝ) (J : Finset ι) (x : ι → Bool) :
    juntaApprox f J x = 𝔼 z, f (J.piecewise x z) :=
  rfl

public theorem dependsOn_juntaApprox (f : (ι → Bool) → ℝ) (J : Finset ι) :
    DependsOn (juntaApprox f J) (J : Set ι) := by
  intro x y hxy
  exact Finset.expect_congr rfl fun z _ => by rw [J.piecewise_congr hxy fun _ _ => rfl]

public theorem juntaApprox_mem_Icc {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (J : Finset ι) (x : ι → Bool) :
    juntaApprox f J x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.le_expect Finset.univ_nonempty fun _ _ => (hf _).1,
    Finset.expect_le Finset.univ_nonempty fun _ _ => (hf _).2⟩

public theorem expect_sub_juntaApprox_sq (f : (ι → Bool) → ℝ) (J : Finset ι) :
    𝔼 x, (f x - juntaApprox f J x) ^ 2 = ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 :=
  expect_sub_expect_piecewise_sq f J

public theorem fourierCoeff_eq_zero_of_dependsOn {u : (ι → Bool) → ℝ} {J S : Finset ι}
    (hu : DependsOn u (J : Set ι)) (hS : ¬ S ⊆ J) :
    fourierCoeff u S = 0 := by
  obtain ⟨i, hiS, hiJ⟩ := Finset.not_subset.1 hS
  have hinv : fourierCoeff u S = -fourierCoeff u S := by
    rw [fourierCoeff, ← expect_neg_distrib]
    refine (Fintype.expect_equiv (flipOn_involutive ({i} : Finset ι)).toPerm
      (fun x => -(u x * chi ℝ S x)) (fun x => u x * chi ℝ S x) fun x => ?_).symm
    have hux : u (flipOn {i} x) = u x :=
      hu (x := flipOn {i} x) (y := x) fun j hj =>
        flipOn_singleton_of_ne (i := i) (j := j) (fun h => hiJ (h ▸ hj)) x
    have hchi : chi ℝ S (flipOn {i} x) = -chi ℝ S x := by
      rw [flipOn_singleton, chi_update_of_mem hiS]
      have hx : chi ℝ S x = (-1 : ℝ) ^ (x i).toNat * chi ℝ (S.erase i) x := by
        conv_lhs => rw [← Function.update_eq_self i x, chi_update_of_mem hiS]
      rw [hx]
      cases x i <;> simp
    change -(u x * chi ℝ S x) = u (flipOn {i} x) * chi ℝ S (flipOn {i} x)
    rw [hux, hchi]
    ring
  linarith

/-- **Remark 25**: A function `f` is within mean square distance `ε` of some function depending only
on `J` if and only if its Fourier weight outside `2^J` is at most `ε`. When `f` is `[0, 1]`-valued,
`juntaApprox f J` itself takes values in `[0, 1]` and realizes this optimal distance. -/
public theorem remark25_junta_approx_iff (f : (ι → Bool) → ℝ) (J : Finset ι) (ε : ℝ) :
    (∃ u : (ι → Bool) → ℝ, DependsOn u (J : Set ι) ∧ 𝔼 x, (f x - u x) ^ 2 ≤ ε) ↔
      ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 ≤ ε := by
  constructor
  · rintro ⟨u, hu, hfu⟩
    refine le_trans ?_ hfu
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun S : Finset ι => fourierCoeff (fun x => f x - u x) S ^ 2)
      (Finset.filter_subset (fun S : Finset ι => ¬ S ⊆ J) Finset.univ)
      (fun _ _ _ => sq_nonneg _)).trans' ?_
    refine Finset.sum_le_sum fun S hS => ?_
    rw [fourierCoeff_sub, fourierCoeff_eq_zero_of_dependsOn hu (Finset.mem_filter.1 hS).2,
      sub_zero]
  · intro hsum
    exact ⟨juntaApprox f J, dependsOn_juntaApprox f J,
      (expect_sub_juntaApprox_sq f J).symm ▸ hsum⟩

/-- **Remark 25 (`[0, 1]`-valued witness)**: when `f` takes values in `[0, 1]` and its Fourier
weight outside `2^J` is at most `ε`, `f` is an `(ε, #J)`-junta witnessed by `juntaApprox f J`. -/
public theorem isApproxJunta_of_sum_not_subset_le {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {J : Finset ι} {ε l : ℝ} (hJl : (#J : ℝ) ≤ l)
    (hsum : ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 ≤ ε) :
    IsApproxJunta f ε l :=
  ⟨J, juntaApprox f J, hJl, dependsOn_juntaApprox f J, juntaApprox_mem_Icc hf J,
    (expect_sub_juntaApprox_sq f J).symm ▸ hsum⟩

public theorem isApproxJunta_mono {f : (ι → Bool) → ℝ} {ε₁ ε₂ l₁ l₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (hl : l₁ ≤ l₂) (h : IsApproxJunta f ε₁ l₁) :
    IsApproxJunta f ε₂ l₂ := by
  obtain ⟨J, u, hJl, huJ, huI, hdist⟩ := h
  exact ⟨J, u, hJl.trans hl, huJ, huI, hdist.trans hε⟩

/-! ### Variance and block sensitivity helpers -/

public theorem expect_variance_restrictFun_le (f : (ι → Bool) → ℝ) (S : Finset ι) :
    𝔼 y, (𝔼 x, (restrictFun f S y x - 𝔼 x', restrictFun f S y x') ^ 2) ≤
      𝔼 x, (f x - 𝔼 x', f x') ^ 2 := by
  rw [expect_variance_restrictFun, expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun _ _ _ => sq_nonneg _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
  intro hE
  subst hE
  exact hU (Finset.disjoint_empty_left S)

public theorem variance_le_one_fourth_of_mem_Icc {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 1 / 4 := by
  set μ := 𝔼 y, f y
  have hpt (x : ι → Bool) : (f x - μ) ^ 2 ≤ (f x - 2 * μ * f x + μ ^ 2) := by
    have hfx : f x ^ 2 ≤ f x := by nlinarith [(hf x).1, (hf x).2]
    linarith [show (f x - μ) ^ 2 = f x ^ 2 - 2 * μ * f x + μ ^ 2 by ring]
  have h1 : 𝔼 x, (f x - μ) ^ 2 ≤ μ * (1 - μ) := by
    calc 𝔼 x, (f x - μ) ^ 2
        ≤ 𝔼 x, (f x - 2 * μ * f x + μ ^ 2) := Finset.expect_le_expect fun x _ => hpt x
      _ = μ * (1 - μ) := by
          simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
            Fintype.expect_const]
          change μ - 2 * μ * μ + μ ^ 2 = μ * (1 - μ)
          ring
  nlinarith [sq_nonneg (μ - 1 / 2)]

public theorem variance_le_expect_sq (f : (ι → Bool) → ℝ) :
    𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, expect_sq_eq_sum_fourierCoeff_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _

public theorem sum_disjoint_le_realBlockSensitivityAt (f : (ι → Bool) → ℝ) (x : ι → Bool)
    {m : ℕ} {B : Fin m → Finset ι} (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∑ i, |f x - f (flipOn (B i) x)| ≤ realBlockSensitivityAt f x := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter fun i => (B i).Nonempty
  let F : Finset (Finset ι) := s.image B
  have hsum : ∑ i, |f x - f (flipOn (B i) x)| = ∑ S ∈ F, |f x - f (flipOn S x)| := by
    rw [Finset.sum_image (f := fun S => |f x - f (flipOn S x)|) (g := B)]
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => (B i).Nonempty)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬(B i).Nonempty),
          |f x - f (flipOn (B i) x)| = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hBi : B i = ∅ := Finset.not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 hi).2
        simp [hBi]
      rw [hzero, add_zero]
    · intro i hi j hj hij
      by_contra hne
      have hdisj := hB hne
      obtain ⟨z, hz⟩ := (Finset.mem_coe.1 hi |> Finset.mem_filter.1).2
      exact Finset.disjoint_left.1 hdisj hz (hij ▸ hz)
  rw [hsum]
  dsimp only [realBlockSensitivityAt]
  refine Finset.le_max' _ _ (Finset.mem_image.2 ⟨F, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
    ?_⟩)
  · intro S hS T hT hST
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hS) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hT) with ⟨j, _, rfl⟩
    exact hB (fun hij => hST (hij ▸ rfl))
  · convert rfl

public theorem sum_disjoint_le_realBlockSensitivity (f : (ι → Bool) → ℝ) (x : ι → Bool)
    {m : ℕ} {B : Fin m → Finset ι} (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∑ i, |f x - f (flipOn (B i) x)| ≤ realBlockSensitivity f :=
  (sum_disjoint_le_realBlockSensitivityAt f x hB).trans
    (Finset.le_max' _ _ (Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩))

public theorem realBlockSensitivityAt_nonneg (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    0 ≤ realBlockSensitivityAt f x := by
  have := sum_disjoint_le_realBlockSensitivityAt f x (m := 0) (B := fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
  simpa using this

public theorem realBlockSensitivity_nonneg (f : (ι → Bool) → ℝ) :
    0 ≤ realBlockSensitivity f :=
  (realBlockSensitivityAt_nonneg f (fun _ => false)).trans
    (Finset.le_max' _ _ (Finset.mem_image.2 ⟨fun _ => false, Finset.mem_univ _, rfl⟩))

end FourierProps

end

end Papers.lipics_itcs_2025_17
