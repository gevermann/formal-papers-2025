module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth O. Roberts, Jeffrey S. Rosenthal,
   "Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms",
   arXiv:2501.16506, https://arxiv.org/abs/2501.16506. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2501_16506.DoubleBirthDeath
public import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Regenerative Path Sample Space and Step Distribution

This module defines the conditional `±1` horizontal step distribution `dbdStepLaw`, the canonical
product probability space `DbdRegenOmega` with `dbdRegenMeasure`, the cycle stopping times
`dbdRegenCycleStop`, the explicit path map `dbdRegenPath`, and the cycle displacement and unit step
bounds used in Section 6 (`\label{sec-proof}`) of Roberts and Rosenthal (`arXiv:2501.16506`).

## Main declarations

* `Papers.«arxiv-2501.16506».dbdStepLaw`, `Papers.«arxiv-2501.16506».integral_cast_dbdStepLaw`,
  `Papers.«arxiv-2501.16506».variance_cast_dbdStepLaw`: conditional `±1` increment law and its
  first two moments.
* `Papers.«arxiv-2501.16506».DbdRegenOmega`, `Papers.«arxiv-2501.16506».dbdStopProb`,
  `Papers.«arxiv-2501.16506».dbdRegenMeasure`: canonical product probability space supporting i.i.d.
  geometric excursions `dbdRegenG`, `dbdRegenH` and `±1` step arrays `dbdRegenE`, `dbdRegenF`.
* `Papers.«arxiv-2501.16506».dbdRegenCycleStop`, `Papers.«arxiv-2501.16506».dbdRegenPath`,
  `Papers.«arxiv-2501.16506».dbdRegenPath_cycle_diff`,
  `Papers.«arxiv-2501.16506».abs_dbdRegenPath_succ_sub_le_one`: regenerative cycle times, path
  evaluation, cycle increment identity, and unit horizontal step bound.

## Source correspondence

* `nonrevtemp.tex`, Section 6 (`\label{sec-proof}`, lines
  805–865): definitions of `\Geom(C)`, `\mu`, stopping times `T_n`, and cycle displacement.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_16506

/-! ### Conditional horizontal step distribution -/

private def dbdStepProb (A B C : ℝ≥0) : unitInterval :=
  if h : C < 1 ∧ A + B + C = 1 then
    ⟨A / (1 - C), div_nonneg A.2 (sub_nonneg.2 h.1.le),
      div_le_one_of_le₀ (by
        have h1 : (A : ℝ) + B + C = 1 := by exact_mod_cast h.2
        linarith [NNReal.coe_nonneg B]) (sub_nonneg.2 h.1.le)⟩
  else 1

private theorem dbdStepProb_coe_eq {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : C < 1) :
    (dbdStepProb A B C : ℝ) = A / (1 - C) := by
  simp [dbdStepProb, hC, hABC]

private theorem one_sub_dbdStepProb_coe_eq {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : C < 1) :
    1 - (dbdStepProb A B C : ℝ) = B / (1 - C) := by
  rw [dbdStepProb_coe_eq hABC hC]
  have h1 : (A : ℝ) + B + C = 1 := by exact_mod_cast hABC
  have hneC : (1 : ℝ) - C ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hC.ne')
  field_simp; linarith

/-- The conditional horizontal step distribution on `ℤ` given no layer flip. -/
def dbdStepLaw (A B C : ℝ≥0) : Measure ℤ :=
  ENNReal.ofReal (dbdStepProb A B C : ℝ) • Measure.dirac (1 : ℤ) +
    ENNReal.ofReal (1 - (dbdStepProb A B C : ℝ)) • Measure.dirac (-1 : ℤ)

theorem dbdStepLaw_eq {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : C < 1) :
    dbdStepLaw A B C =
      ((A / (1 - C) : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 : ℤ) +
        ((B / (1 - C) : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-1 : ℤ) := by
  have hsub : (1 : ℝ) - C = ((1 - C : ℝ≥0) : ℝ) := (NNReal.coe_sub hC.le).symm
  rw [dbdStepLaw, one_sub_dbdStepProb_coe_eq hABC hC, dbdStepProb_coe_eq hABC hC, hsub,
    ← NNReal.coe_div, ← NNReal.coe_div, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

instance instIsProbabilityMeasureDbdStepLaw (A B C : ℝ≥0) :
    IsProbabilityMeasure (dbdStepLaw A B C) := by
  refine ⟨?_⟩
  simp only [dbdStepLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (dbdStepProb A B C).2.1 (sub_nonneg.2 (dbdStepProb A B C).2.2)]
  simp

private theorem dbdStepLaw_apply_singleton (A B C : ℝ≥0) (k : ℤ) :
    dbdStepLaw A B C {k} =
      (if k = 1 then ENNReal.ofReal (dbdStepProb A B C : ℝ) else 0) +
      (if k = -1 then ENNReal.ofReal (1 - (dbdStepProb A B C : ℝ)) else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · simp [dbdStepLaw, Measure.dirac_apply']
  · rcases eq_or_ne k (-1) with rfl | h2
    · simp [dbdStepLaw, Measure.dirac_apply']
    · simp [dbdStepLaw, Measure.dirac_apply', h1, h2]

@[simp] theorem dbdStepLaw_apply_one {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : C < 1) :
    dbdStepLaw A B C {1} = ((A / (1 - C) : ℝ≥0) : ℝ≥0∞) := by
  have hsub : (1 : ℝ) - C = ((1 - C : ℝ≥0) : ℝ) := (NNReal.coe_sub hC.le).symm
  rw [dbdStepLaw_apply_singleton, ite_eq_left rfl, ite_eq_right (by decide), add_zero,
    dbdStepProb_coe_eq hABC hC, hsub, ← NNReal.coe_div, ENNReal.ofReal_coe_nnreal]

@[simp] theorem dbdStepLaw_apply_neg_one {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : C < 1) :
    dbdStepLaw A B C {-1} = ((B / (1 - C) : ℝ≥0) : ℝ≥0∞) := by
  have hsub : (1 : ℝ) - C = ((1 - C : ℝ≥0) : ℝ) := (NNReal.coe_sub hC.le).symm
  rw [dbdStepLaw_apply_singleton, ite_eq_right (by decide), ite_eq_left rfl, zero_add,
    one_sub_dbdStepProb_coe_eq hABC hC, hsub, ← NNReal.coe_div, ENNReal.ofReal_coe_nnreal]

@[simp] theorem dbdStepLaw_eq_dirac_one_of_eq_one {A B C : ℝ≥0} (hC : C = 1) :
    dbdStepLaw A B C = Measure.dirac 1 := by
  have hprob : (dbdStepProb A B C : ℝ) = 1 := by simp [dbdStepProb, hC]
  simp [dbdStepLaw, hprob]

theorem dbdStepLaw_apply_singleton_of_ne {A B C : ℝ≥0} {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    dbdStepLaw A B C {k} = 0 := by
  rw [dbdStepLaw_apply_singleton, ite_eq_right (fun h ↦ False.elim (hk1 h)),
    ite_eq_right (fun h ↦ False.elim (hkm1 h)), add_zero]

theorem ae_eq_one_or_neg_one_dbdStepLaw (A B C : ℝ≥0) :
    ∀ᵐ x ∂dbdStepLaw A B C, x = 1 ∨ x = -1 := by
  have hsum : ENNReal.ofReal (dbdStepProb A B C : ℝ) +
      ENNReal.ofReal (1 - (dbdStepProb A B C : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_add (dbdStepProb A B C).2.1 (sub_nonneg.2 (dbdStepProb A B C).2.2)]
    simp
  rw [ae_iff, show {x : ℤ | ¬ (x = 1 ∨ x = -1)} = ({1, -1} : Set ℤ)ᶜ from by ext x; simp,
    prob_compl_eq_one_sub (by measurability), ← Set.singleton_union,
    measure_union (by simp) (measurableSet_singleton _),
    dbdStepLaw_apply_singleton, dbdStepLaw_apply_singleton,
    ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
    add_zero, zero_add, hsum, tsub_self]

theorem memLp_cast_dbdStepLaw (A B C : ℝ≥0) :
    MemLp (fun x : ℤ ↦ (x : ℝ)) 2 (dbdStepLaw A B C) := by
  refine MemLp.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_eq_one_or_neg_one_dbdStepLaw A B C] with x hx
  rcases hx with rfl | rfl <;> norm_num

theorem integral_cast_dbdStepLaw {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : C < 1) :
    ∫ x : ℤ, (x : ℝ) ∂dbdStepLaw A B C = ((A : ℝ) - B) / (1 - C) := by
  rw [dbdStepLaw, integral_add_measure
    (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
    (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (dbdStepProb A B C).2.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 (dbdStepProb A B C).2.2),
    smul_eq_mul, smul_eq_mul, Int.cast_one, mul_one, Int.cast_neg, mul_neg]
  have h1 : (dbdStepProb A B C : ℝ) = A / (1 - C) := dbdStepProb_coe_eq hABC hC
  have h2 : 1 - (dbdStepProb A B C : ℝ) = B / (1 - C) := one_sub_dbdStepProb_coe_eq hABC hC
  rw [h2, h1]
  ring

theorem integral_cast_sq_dbdStepLaw (A B C : ℝ≥0) :
    ∫ x : ℤ, (x : ℝ) ^ 2 ∂dbdStepLaw A B C = 1 := by
  have hae : (fun x : ℤ ↦ (x : ℝ) ^ 2) =ᵐ[dbdStepLaw A B C] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_eq_one_or_neg_one_dbdStepLaw A B C] with x hx
    rcases hx with rfl | rfl <;> norm_num
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

theorem variance_cast_dbdStepLaw {A B C : ℝ≥0} (hABC : A + B + C = 1) (hC : C < 1) :
    variance (fun x : ℤ ↦ (x : ℝ)) (dbdStepLaw A B C) =
      1 - ((A : ℝ) - B) ^ 2 / (1 - C) ^ 2 := by
  rw [variance_eq_sub (memLp_cast_dbdStepLaw A B C)]
  simp only [Pi.pow_apply]
  rw [integral_cast_sq_dbdStepLaw, integral_cast_dbdStepLaw hABC hC, div_pow]

/-! ### Canonical regenerative sample space and cycle paths -/

/-- Canonical regenerative sample space supporting the initial horizontal state, excursion
waiting-time sequences, and conditional `±1` horizontal step arrays. -/
abbrev DbdRegenOmega := ℤ × (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ)

/-- Clamping `C : ℝ≥0` into `unitInterval` (`[0, 1]`). -/
def dbdStopProb (C : ℝ≥0) : unitInterval :=
  ⟨min (C : ℝ) 1, le_min C.2 zero_le_one, min_le_right _ _⟩

@[simp] theorem dbdStopProb_coe_of_le_one {C : ℝ≥0} (hC : C ≤ 1) :
    (dbdStopProb C : ℝ) = C := by
  simp [dbdStopProb, min_eq_left (by exact_mod_cast hC : (C : ℝ) ≤ 1)]

theorem dbdStopProb_ne_zero {C : ℝ≥0} (hC0 : 0 < C) (hC1 : C ≤ 1) :
    dbdStopProb C ≠ 0 := fun h ↦
  hC0.ne' (by exact_mod_cast (dbdStopProb_coe_of_le_one hC1 ▸ congrArg Subtype.val h : (C : ℝ) = 0))

/-- When `C = 1`, `dbdStopProb C` equals `1 : unitInterval`. -/
theorem dbdStopProb_eq_one_of_eq_one {C : ℝ≥0} (hC : C = 1) :
    dbdStopProb C = 1 := by
  ext; simp [dbdStopProb, hC]

/-- Product law of a sequence of geometric waiting times `geometricMeasure (dbdStopProb C)`. -/
def dbdGeomSeqMeasure (C : ℝ≥0) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ geometricMeasure (dbdStopProb C)

theorem dbdGeomSeqMeasure_def (C : ℝ≥0) :
    dbdGeomSeqMeasure C = Measure.infinitePi fun _ : ℕ ↦ geometricMeasure (dbdStopProb C) := by
  rw [dbdGeomSeqMeasure]

/-- Product law of a matrix of conditional `±1` step increments `dbdStepLaw A B C`. -/
def dbdStepMatMeasure (A B C : ℝ≥0) : Measure (ℕ → ℕ → ℤ) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C

theorem dbdStepMatMeasure_def (A B C : ℝ≥0) :
    dbdStepMatMeasure A B C =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C := by
  rw [dbdStepMatMeasure]

instance instIsProbabilityMeasureDbdGeomSeq (C : ℝ≥0) :
    IsProbabilityMeasure (dbdGeomSeqMeasure C) := by
  unfold dbdGeomSeqMeasure; infer_instance

instance instIsProbabilityMeasureDbdStepMat (A B C : ℝ≥0) :
    IsProbabilityMeasure (dbdStepMatMeasure A B C) := by
  unfold dbdStepMatMeasure; infer_instance

/-- The canonical product probability measure on `DbdRegenOmega`. -/
def dbdRegenMeasure (ν₀ : Measure ℤ) (A B C : ℝ≥0) : Measure DbdRegenOmega :=
  ν₀.prod ((dbdGeomSeqMeasure C).prod ((dbdGeomSeqMeasure C).prod
    ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C))))

theorem dbdRegenMeasure_def (ν₀ : Measure ℤ) (A B C : ℝ≥0) :
    dbdRegenMeasure ν₀ A B C =
      ν₀.prod ((dbdGeomSeqMeasure C).prod ((dbdGeomSeqMeasure C).prod
        ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C)))) := by
  rw [dbdRegenMeasure]

instance instIsProbabilityMeasureDbdRegenMeasure (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    (A B C : ℝ≥0) : IsProbabilityMeasure (dbdRegenMeasure ν₀ A B C) := by
  unfold dbdRegenMeasure; infer_instance

/-- Initial horizontal position coordinate on `DbdRegenOmega`. -/
@[expose] def dbdRegenX₀ (ω : DbdRegenOmega) : ℤ := ω.1

/-- Excursion waiting time in `ℤ × {true}` during cycle `n` on `DbdRegenOmega`. -/
@[expose] def dbdRegenG (ω : DbdRegenOmega) (n : ℕ) : ℕ := ω.2.1 n

/-- Excursion waiting time in `ℤ × {false}` during cycle `n` on `DbdRegenOmega`. -/
@[expose] def dbdRegenH (ω : DbdRegenOmega) (n : ℕ) : ℕ := ω.2.2.1 n

/-- Conditional `+`-excursion horizontal increments during cycle `n` on `DbdRegenOmega`. -/
@[expose] def dbdRegenE (ω : DbdRegenOmega) (n i : ℕ) : ℤ := ω.2.2.2.1 n i

/-- Conditional `-`-excursion horizontal increments (relative to `-1`) during cycle `n`. -/
@[expose] def dbdRegenF (ω : DbdRegenOmega) (n i : ℕ) : ℤ := ω.2.2.2.2 n i

@[simp] theorem measurable_dbdRegenX₀ : Measurable dbdRegenX₀ := measurable_fst
@[simp] theorem measurable_dbdRegenG (n : ℕ) : Measurable (fun ω : DbdRegenOmega ↦ dbdRegenG ω n) :=
  (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
@[simp] theorem measurable_dbdRegenH (n : ℕ) : Measurable (fun ω : DbdRegenOmega ↦ dbdRegenH ω n) :=
  (measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
@[simp] theorem measurable_dbdRegenE (n i : ℕ) :
    Measurable (fun ω : DbdRegenOmega ↦ dbdRegenE ω n i) :=
  (measurable_pi_apply i).comp ((measurable_pi_apply n).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
@[simp] theorem measurable_dbdRegenF (n i : ℕ) :
    Measurable (fun ω : DbdRegenOmega ↦ dbdRegenF ω n i) :=
  (measurable_pi_apply i).comp ((measurable_pi_apply n).comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

/-- Cumulative regenerative cycle stopping times `T_0 = 0`, `T_{n+1} = T_n + G_n + H_n + 2`. -/
@[expose] def dbdRegenCycleStop {Ω' : Type*} (G H : ℕ → Ω' → ℕ) : ℕ → Ω' → ℕ
  | 0, _ => 0
  | n + 1, ω => dbdRegenCycleStop G H n ω + (G n ω + H n ω + 2)

@[simp] theorem dbdRegenCycleStop_zero {Ω' : Type*} (G H : ℕ → Ω' → ℕ) (ω : Ω') :
    dbdRegenCycleStop G H 0 ω = 0 := rfl

@[simp] theorem dbdRegenCycleStop_succ {Ω' : Type*} (G H : ℕ → Ω' → ℕ) (n : ℕ) (ω : Ω') :
    dbdRegenCycleStop G H (n + 1) ω = dbdRegenCycleStop G H n ω + (G n ω + H n ω + 2) := rfl

/-- Interleaving of two `ℕ`-indexed sequences by parity. -/
def interleaveSeq {α : Type*} (u v : ℕ → α) : ℕ → α :=
  fun k ↦ if k % 2 = 0 then u (k / 2) else v (k / 2)

@[simp] theorem interleaveSeq_zero {α : Type*} (u v : ℕ → α) :
    interleaveSeq u v 0 = u 0 := by
  simp [interleaveSeq]

@[simp] theorem interleaveSeq_one {α : Type*} (u v : ℕ → α) :
    interleaveSeq u v 1 = v 0 := by
  simp [interleaveSeq]

theorem interleaveSeq_apply {α : Type*} (u v : ℕ → α) (k : ℕ) :
    interleaveSeq u v k = if k % 2 = 0 then u (k / 2) else v (k / 2) := by
  rw [interleaveSeq]

@[simp] theorem interleaveSeq_two_mul {α : Type*} (u v : ℕ → α) (j : ℕ) :
    interleaveSeq u v (2 * j) = u j := by
  simp [interleaveSeq]

@[simp] theorem interleaveSeq_two_mul_add_one {α : Type*} (u v : ℕ → α) (j : ℕ) :
    interleaveSeq u v (2 * j + 1) = v j := by
  simp [interleaveSeq, show (2 * j + 1) / 2 = j by omega]

theorem interleaveSeq_add_two {α : Type*} (u v : ℕ → α) (k : ℕ) :
    interleaveSeq u v (k + 2) = interleaveSeq (fun n ↦ u (n + 1)) (fun n ↦ v (n + 1)) k := by
  simp only [interleaveSeq, show (k + 2) % 2 = k % 2 by omega,
    show (k + 2) / 2 = k / 2 + 1 by omega]

theorem measurable_interleaveSeq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : β → ℕ → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun b ↦ interleaveSeq (f b) (g b)) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  by_cases hk : k % 2 = 0 <;> simp only [interleaveSeq, hk, ↓reduceIte]
  · exact (measurable_pi_apply (k / 2)).comp hf
  · exact (measurable_pi_apply (k / 2)).comp hg

/-- Path built by alternating half-cycle excursions of lengths `g k` and increment rows `e k`. -/
def halfCyclePath (x : ℤ) (b : Bool) (g : ℕ → ℕ) (e : ℕ → ℕ → ℤ) (t : ℕ) : ℤ × Bool :=
  if ht : t ≤ g 0 then
    (x + (if b then (1 : ℤ) else -1) * ∑ i ∈ Finset.range t, e 0 i, b)
  else
    let xEnd := x + (if b then (1 : ℤ) else -1) * ∑ i ∈ Finset.range (g 0), e 0 i
    halfCyclePath xEnd (!b) (fun n ↦ g (n + 1)) (fun n ↦ e (n + 1)) (t - (g 0 + 1))
termination_by t
decreasing_by omega

theorem halfCyclePath_zero (x : ℤ) (b : Bool) (g : ℕ → ℕ) (e : ℕ → ℕ → ℤ) :
    halfCyclePath x b g e 0 = (x, b) := by
  rw [halfCyclePath]; simp

theorem halfCyclePath_of_le (x : ℤ) (b : Bool) (g : ℕ → ℕ) (e : ℕ → ℕ → ℤ)
    {t : ℕ} (ht : t ≤ g 0) :
    halfCyclePath x b g e t =
      (x + (if b then (1 : ℤ) else -1) * ∑ i ∈ Finset.range t, e 0 i, b) := by
  rw [halfCyclePath]; exact dite_eq_left ht

theorem halfCyclePath_of_gt (x : ℤ) (b : Bool) (g : ℕ → ℕ) (e : ℕ → ℕ → ℤ)
    {t : ℕ} (ht : g 0 < t) :
    halfCyclePath x b g e t =
      halfCyclePath (x + (if b then (1 : ℤ) else -1) * ∑ i ∈ Finset.range (g 0), e 0 i)
        (!b) (fun n ↦ g (n + 1)) (fun n ↦ e (n + 1)) (t - (g 0 + 1)) := by
  rw [halfCyclePath]; exact dite_eq_right (not_le.2 ht)

theorem halfCyclePath_fullCycle (x : ℤ) (g : ℕ → ℕ) (e : ℕ → ℕ → ℤ) (t : ℕ) :
    halfCyclePath x true g e (g 0 + g 1 + 2 + t) =
      halfCyclePath (x + (∑ i ∈ Finset.range (g 0), e 0 i) - ∑ i ∈ Finset.range (g 1), e 1 i)
        true (fun n ↦ g (n + 2)) (fun n ↦ e (n + 2)) t := by
  rw [halfCyclePath_of_gt _ _ _ _ (by omega : g 0 < g 0 + g 1 + 2 + t),
    show g 0 + g 1 + 2 + t - (g 0 + 1) = g 1 + 1 + t by omega,
    halfCyclePath_of_gt _ _ _ _ (by omega : g 1 < g 1 + 1 + t),
    show g 1 + 1 + t - (g 1 + 1) = t by omega]
  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, one_mul, neg_one_mul, Bool.not_false,
    sub_eq_add_neg]

private lemma abs_halfCyclePath_succ_sub_le_one (x : ℤ) (b : Bool) (g : ℕ → ℕ) (e : ℕ → ℕ → ℤ)
    (he : ∀ k i, |e k i| ≤ 1) (t : ℕ) :
    |(halfCyclePath x b g e (t + 1)).1 - (halfCyclePath x b g e t).1| ≤ 1 := by
  induction t using Nat.strong_induction_on generalizing x b g e with
  | ind t ih =>
    by_cases ht1 : t + 1 ≤ g 0
    · rw [halfCyclePath_of_le _ _ _ _ ht1, halfCyclePath_of_le _ _ _ _ (by omega : t ≤ g 0)]
      simp only [Finset.sum_range_succ, mul_add]
      have hsub :
          (x + ((if b then (1 : ℤ) else -1) * ∑ i ∈ Finset.range t, e 0 i +
              (if b then (1 : ℤ) else -1) * e 0 t)) -
            (x + (if b then (1 : ℤ) else -1) * ∑ i ∈ Finset.range t, e 0 i) =
            (if b then (1 : ℤ) else -1) * e 0 t := by ring
      rw [hsub, abs_mul]
      cases b <;> simpa using he 0 t
    · by_cases ht0 : t ≤ g 0
      · have hgt : g 0 = t := by omega
        subst hgt
        rw [halfCyclePath_of_le _ _ _ _ le_rfl,
          halfCyclePath_of_gt _ _ _ _ (Nat.lt_succ_self (g 0)),
          Nat.sub_self, halfCyclePath_zero]
        simp
      · have hgt0 : g 0 < t := not_le.1 ht0
        have hgt1 : g 0 < t + 1 := by omega
        rw [halfCyclePath_of_gt _ _ _ _ hgt1, halfCyclePath_of_gt _ _ _ _ hgt0,
          show t + 1 - (g 0 + 1) = (t - (g 0 + 1)) + 1 by omega]
        exact ih (t - (g 0 + 1)) (by omega) _ (!b) (fun n ↦ g (n + 1)) (fun n ↦ e (n + 1))
          (fun k i ↦ he (k + 1) i)

/-- Explicit regenerative path `dbdRegenPath X₀ G H E F t ω : ℤ × Bool`. -/
def dbdRegenPath {Ω' : Type*} (X₀ : Ω' → ℤ) (G H : ℕ → Ω' → ℕ)
    (E F : ℕ → ℕ → Ω' → ℤ) (t : ℕ) (ω : Ω') : ℤ × Bool :=
  halfCyclePath (X₀ ω) true
    (interleaveSeq (fun n ↦ G n ω) (fun n ↦ H n ω))
    (interleaveSeq (fun n i ↦ E n i ω) (fun n i ↦ F n i ω)) t

theorem dbdRegenPath_def {Ω' : Type*} (X₀ : Ω' → ℤ) (G H : ℕ → Ω' → ℕ)
    (E F : ℕ → ℕ → Ω' → ℤ) (t : ℕ) (ω : Ω') :
    dbdRegenPath X₀ G H E F t ω =
      halfCyclePath (X₀ ω) true
        (interleaveSeq (fun n ↦ G n ω) (fun n ↦ H n ω))
        (interleaveSeq (fun n i ↦ E n i ω) (fun n i ↦ F n i ω)) t := by
  rw [dbdRegenPath]

@[simp] theorem dbdRegenPath_zero {Ω' : Type*} (X₀ : Ω' → ℤ) (G H : ℕ → Ω' → ℕ)
    (E F : ℕ → ℕ → Ω' → ℤ) (ω : Ω') :
    dbdRegenPath X₀ G H E F 0 ω = (X₀ ω, true) := by
  rw [dbdRegenPath_def, halfCyclePath_zero]

private theorem dbdRegenPath_add_cycleStop {Ω' : Type*} (X₀ : Ω' → ℤ) (G H : ℕ → Ω' → ℕ)
    (E F : ℕ → ℕ → Ω' → ℤ) (n t : ℕ) (ω : Ω') :
    dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω + t) ω =
      halfCyclePath
        (dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1
        true
        (interleaveSeq (fun k ↦ G (n + k) ω) (fun k ↦ H (n + k) ω))
        (interleaveSeq (fun k i ↦ E (n + k) i ω) (fun k i ↦ F (n + k) i ω)) t ∧
      (dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).2 = true := by
  induction n generalizing t with
  | zero => simp [dbdRegenPath_def, halfCyclePath_zero]
  | succ n ih =>
    have hshG : (fun m ↦ interleaveSeq (fun k ↦ G (n + k) ω) (fun k ↦ H (n + k) ω) (m + 2)) =
        interleaveSeq (fun k ↦ G (n + 1 + k) ω) (fun k ↦ H (n + 1 + k) ω) := by
      funext m; rw [interleaveSeq_add_two]
      congr 1 <;> funext k <;> rw [Nat.add_comm k 1, ← Nat.add_assoc]
    have hshE : (fun m ↦ interleaveSeq (fun k i ↦ E (n + k) i ω)
        (fun k i ↦ F (n + k) i ω) (m + 2)) =
        interleaveSeq (fun k i ↦ E (n + 1 + k) i ω) (fun k i ↦ F (n + 1 + k) i ω) := by
      funext m; rw [interleaveSeq_add_two]
      congr 1 <;> funext k <;> rw [Nat.add_comm k 1, ← Nat.add_assoc]
    have ihstep := ih (G n ω + H n ω + 2 + t)
    rw [show dbdRegenCycleStop G H n ω + (G n ω + H n ω + 2 + t) =
        dbdRegenCycleStop G H (n + 1) ω + t by simp; omega] at ihstep
    have hfull := halfCyclePath_fullCycle
      (dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1
      (interleaveSeq (fun k ↦ G (n + k) ω) (fun k ↦ H (n + k) ω))
      (interleaveSeq (fun k i ↦ E (n + k) i ω) (fun k i ↦ F (n + k) i ω)) t
    simp only [interleaveSeq_zero, interleaveSeq_one] at hfull
    rw [hshG, hshE] at hfull
    change halfCyclePath (dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1 true
      (interleaveSeq (fun k ↦ G (n + k) ω) (fun k ↦ H (n + k) ω))
      (interleaveSeq (fun k i ↦ E (n + k) i ω) (fun k i ↦ F (n + k) i ω)) (G n ω + H n ω + 2 + t) =
      halfCyclePath ((dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1 +
        (∑ i ∈ Finset.range (G n ω), E n i ω) - ∑ i ∈ Finset.range (H n ω), F n i ω) true
      (interleaveSeq (fun k ↦ G (n + 1 + k) ω) (fun k ↦ H (n + 1 + k) ω))
      (interleaveSeq (fun k i ↦ E (n + 1 + k) i ω) (fun k i ↦ F (n + 1 + k) i ω)) t at hfull
    rw [hfull] at ihstep
    have ihstep0 := ih (G n ω + H n ω + 2)
    rw [show dbdRegenCycleStop G H n ω + (G n ω + H n ω + 2) =
        dbdRegenCycleStop G H (n + 1) ω by simp] at ihstep0
    have hfull0 := halfCyclePath_fullCycle
      (dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1
      (interleaveSeq (fun k ↦ G (n + k) ω) (fun k ↦ H (n + k) ω))
      (interleaveSeq (fun k i ↦ E (n + k) i ω) (fun k i ↦ F (n + k) i ω)) 0
    simp only [interleaveSeq_zero, interleaveSeq_one, add_zero, halfCyclePath_zero] at hfull0
    change halfCyclePath (dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1 true
      (interleaveSeq (fun k ↦ G (n + k) ω) (fun k ↦ H (n + k) ω))
      (interleaveSeq (fun k i ↦ E (n + k) i ω) (fun k i ↦ F (n + k) i ω)) (G n ω + H n ω + 2) =
      ((dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1 +
        (∑ i ∈ Finset.range (G n ω), E n i ω) - ∑ i ∈ Finset.range (H n ω), F n i ω, true) at hfull0
    rw [hfull0] at ihstep0; rw [ihstep.1, ihstep0.1]; exact ⟨rfl, rfl⟩

/-- **Pointwise regenerative cycle displacement identity**: along `dbdRegenPath`, the horizontal
displacement across cycle `n` equals `∑ i < G_n, E_{n,i} - ∑ i < H_n, F_{n,i}`. -/
theorem dbdRegenPath_cycle_diff {Ω' : Type*} (X₀ : Ω' → ℤ) (G H : ℕ → Ω' → ℕ)
    (E F : ℕ → ℕ → Ω' → ℤ) (n : ℕ) (ω : Ω') :
    (dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H (n + 1) ω) ω).1 -
        (dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1 =
      (∑ i ∈ Finset.range (G n ω), E n i ω) - (∑ i ∈ Finset.range (H n ω), F n i ω) := by
  have h := (dbdRegenPath_add_cycleStop X₀ G H E F n (G n ω + H n ω + 2) ω).1
  rw [← dbdRegenCycleStop_succ] at h
  have hfull := halfCyclePath_fullCycle
    (dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1
    (interleaveSeq (fun k ↦ G (n + k) ω) (fun k ↦ H (n + k) ω))
    (interleaveSeq (fun k i ↦ E (n + k) i ω) (fun k i ↦ F (n + k) i ω)) 0
  simp only [interleaveSeq_zero, interleaveSeq_one, add_zero, halfCyclePath_zero] at hfull
  change halfCyclePath (dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1 true
    (interleaveSeq (fun k ↦ G (n + k) ω) (fun k ↦ H (n + k) ω))
    (interleaveSeq (fun k i ↦ E (n + k) i ω) (fun k i ↦ F (n + k) i ω)) (G n ω + H n ω + 2) =
    ((dbdRegenPath X₀ G H E F (dbdRegenCycleStop G H n ω) ω).1 +
      (∑ i ∈ Finset.range (G n ω), E n i ω) - ∑ i ∈ Finset.range (H n ω), F n i ω, true) at hfull
  rw [h, hfull]; simp only; ring

/-- Horizontal single-step bound: whenever all `E n i ω` and `F n i ω` lie in `{-1, 0, 1}`,
consecutive horizontal positions of `dbdRegenPath` differ by at most `1`. -/
theorem abs_dbdRegenPath_succ_sub_le_one {Ω' : Type*} (X₀ : Ω' → ℤ) (G H : ℕ → Ω' → ℕ)
    (E F : ℕ → ℕ → Ω' → ℤ) {ω : Ω'}
    (hE : ∀ n i, |E n i ω| ≤ 1) (hF : ∀ n i, |F n i ω| ≤ 1) (t : ℕ) :
    |(dbdRegenPath X₀ G H E F (t + 1) ω).1 - (dbdRegenPath X₀ G H E F t ω).1| ≤ 1 := by
  refine abs_halfCyclePath_succ_sub_le_one (X₀ ω) true _ _ (fun k i ↦ ?_) t
  dsimp only [interleaveSeq]
  split_ifs
  · exact hE _ _
  · exact hF _ _

end Papers.arxiv_2501_16506

end
