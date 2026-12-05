module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Roughan, "Evolutionary Generation
   of Random Surreal Numbers for Benchmarking", arXiv:2504.07152 (v1),
   https://arxiv.org/abs/2504.07152, DOI: https://doi.org/10.1145/3712255.3726584. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07152.Splitting
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

/-!
# Stochastic Ensemble Distributions and Clade Markov Transitions

This module formalizes the stochastic sampling distributions and clade Markov transition kernels of
Section 3 (Algorithm 1) of Matthew Roughan, *"Evolutionary Generation of Random Surreal Numbers for
Benchmarking"* (`arXiv:2504.07152v1`), under standard Lean axioms:

## Main declarations

- `Papers.arxiv_2504_07152.poissonParentPMF`, `Papers.arxiv_2504_07152.uniformSplitPMF`,
  `Papers.arxiv_2504_07152.binomialSplitPMF`, `Papers.arxiv_2504_07152.parentDrawPMF`,
  `Papers.arxiv_2504_07152.iidVecPMF`: Poisson parent-count distribution, Uniform and symmetric
  Binomial split-point distributions, generation-weighted parent selection, and i.i.d. vector draws.
- `Papers.arxiv_2504_07152.offspringPMF`, `Papers.arxiv_2504_07152.cladeStepPMF`,
  `Papers.arxiv_2504_07152.numericOffspringPMF`,
  `Papers.arxiv_2504_07152.numericCladeStepPMF`: literal and tie-safe single-offspring and clade
  Markov kernels, together with `map_generation_numericOffspringPMF_eq` proving that both induce
  identical generation distributions.
- `Papers.arxiv_2504_07152.exists_not_isNumeric_mem_support_offspringPMF`: positive-probability
  non-numeric offspring witness under literal `offspringPMF` from `initialClade g0Max`.

## Source correspondence

- Section 3 (`paper.tex`, lines 310–355): Algorithm 1, `Poisson(λ)`, `U(0, n_p)`, and
  `Bin(n_p, 1 / 2)`. For notes on tie-safe interior splitting (`numericOffspringPMF`), see
  `README.md#formalization-notes`.
-/

public noncomputable section

open scoped ENNReal NNReal

universe u

namespace Papers.arxiv_2504_07152

open SetTheory ProbabilityTheory MeasureTheory

/-- Poisson parent-count distribution `D_p = Poisson(λ)` on `ℕ`. -/
def poissonParentPMF (lam : ℝ≥0) : PMF ℕ := (ProbabilityTheory.poissonMeasure lam).toPMF

theorem poissonParentPMF_def (lam : ℝ≥0) :
    poissonParentPMF lam = (ProbabilityTheory.poissonMeasure lam).toPMF := by rfl

@[simp, grind =] theorem poissonParentPMF_apply (lam : ℝ≥0) (k : ℕ) :
    poissonParentPMF lam k =
      ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ)) := by
  rw [poissonParentPMF_def, Measure.toPMF_apply, ProbabilityTheory.poissonMeasure_singleton]

/-- Discrete uniform split-point distribution `D_s(n_p) = U(0, n_p)` on `Fin (n_p + 1)`. -/
def uniformSplitPMF (np : ℕ) : PMF (Fin (np + 1)) := PMF.uniformFintype (Fin (np + 1))

theorem uniformSplitPMF_def (np : ℕ) :
    uniformSplitPMF np = PMF.uniformFintype (Fin (np + 1)) := by rfl

@[simp, grind =] theorem uniformSplitPMF_apply (np : ℕ) (s : Fin (np + 1)) :
    uniformSplitPMF np s = ((np + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformSplitPMF_def, PMF.uniformFintype_apply, Fintype.card_fin]

/-- Symmetry of `uniformSplitPMF np` under `Fin.rev` (`s ↦ n_p - s`). -/
theorem uniformSplitPMF_rev (np : ℕ) (s : Fin (np + 1)) :
    uniformSplitPMF np s.rev = uniformSplitPMF np s := by simp

/-- Normalization identity `∑ s, 2 ^ (-n_p) * C(n_p, s) = 1` for `binomialSplitPMF`. -/
theorem sum_binomialSplitWeight (np : ℕ) :
    ∑ s : Fin (np + 1), ((2 : ℝ≥0∞) ^ np)⁻¹ * (np.choose s.val : ℝ≥0∞) = 1 := by
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ (np.choose k : ℝ≥0∞)),
    ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (pow_ne_zero np (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

/-- Symmetric binomial split-point distribution `D_s(n_p) = Bin(n_p, 1 / 2)` on `Fin (n_p + 1)`. -/
def binomialSplitPMF (np : ℕ) : PMF (Fin (np + 1)) :=
  PMF.ofFintype (fun s : Fin (np + 1) ↦ ((2 : ℝ≥0∞) ^ np)⁻¹ * (np.choose s.val : ℝ≥0∞))
    (sum_binomialSplitWeight np)

theorem binomialSplitPMF_def (np : ℕ) :
    binomialSplitPMF np =
      PMF.ofFintype (fun s : Fin (np + 1) ↦ ((2 : ℝ≥0∞) ^ np)⁻¹ * (np.choose s.val : ℝ≥0∞))
        (sum_binomialSplitWeight np) := by rfl

@[simp, grind =] theorem binomialSplitPMF_apply (np : ℕ) (s : Fin (np + 1)) :
    binomialSplitPMF np s = ((2 : ℝ≥0∞) ^ np)⁻¹ * (np.choose s.val : ℝ≥0∞) := by
  rw [binomialSplitPMF_def, PMF.ofFintype_apply]

/-- Symmetry of `binomialSplitPMF np` under `Fin.rev` (`s ↦ n_p - s`). -/
theorem binomialSplitPMF_rev (np : ℕ) (s : Fin (np + 1)) :
    binomialSplitPMF np s.rev = binomialSplitPMF np s := by
  rw [binomialSplitPMF_apply, binomialSplitPMF_apply, Fin.val_rev,
    show np + 1 - (s.val + 1) = np - s.val by omega,
    Nat.choose_symm (Nat.le_of_lt_succ s.isLt)]

/-- Pushing `binomialSplitPMF np` forward to `ℕ` yields Mathlib's `ProbabilityTheory.binomial`
with success probability `1 / 2`. -/
theorem map_val_binomialSplitPMF (np : ℕ) :
    (binomialSplitPMF np).map Fin.val =
      (ProbabilityTheory.binomial np ⟨1 / 2, by norm_num, by norm_num⟩).toPMF := by
  classical
  ext k
  rw [PMF.map_apply, Measure.toPMF_apply, ProbabilityTheory.binomial_singleton, tsum_fintype]
  by_cases hk : k ≤ np
  · rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (np + 1))
      (fun b _ hb ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · simp only [↓reduceIte, binomialSplitPMF_apply]
      have hpow : (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (np - k) = (2 : ℝ)⁻¹ ^ np := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          show (1 - (2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ by norm_num, ← pow_add, Nat.add_sub_of_le hk]
      rw [mul_assoc, hpow, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow, mul_comm]
    · split_ifs with h
      · exact absurd (Fin.ext h.symm) hb
      · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul, ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hs <;> [omega; rfl]

/-- Positivity of total parent weight when some clade member has positive weight. -/
theorem sum_parentWeight_ne_zero {C : List PGame.{u}} {w : ℕ → ℝ≥0}
    (hw : ∃ x ∈ C, 0 < w (generation x)) :
    (∑' idx : Fin C.length, (w (generation C[idx.val]) : ℝ≥0∞)) ≠ 0 := by
  rw [tsum_fintype]
  obtain ⟨x, hxC, hwx⟩ := hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxC
  refine ne_of_gt (lt_of_lt_of_le (ENNReal.coe_pos.mpr hwx) ?_)
  exact Finset.single_le_sum (f := fun b : Fin C.length ↦ (w (generation C[b.val]) : ℝ≥0∞))
    (fun _ _ ↦ zero_le) (Finset.mem_univ (⟨i, hi⟩ : Fin C.length))

/-- Finiteness of total parent weight on a finite clade `C`. -/
theorem sum_parentWeight_ne_top (C : List PGame.{u}) (w : ℕ → ℝ≥0) :
    (∑' idx : Fin C.length, (w (generation C[idx.val]) : ℝ≥0∞)) ≠ ∞ := by
  rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.coe_ne_top

/-- Weighted parent draw from a finite clade `C` with generation weights `w(g(x))`. -/
def parentDrawPMF (C : List PGame.{u}) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) : PMF PGame.{u} :=
  (PMF.normalize (fun idx : Fin C.length ↦ (w (generation C[idx.val]) : ℝ≥0∞))
    (sum_parentWeight_ne_zero hw) (sum_parentWeight_ne_top C w)).map
    (fun idx : Fin C.length ↦ C[idx.val])

theorem parentDrawPMF_def (C : List PGame.{u}) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) :
    parentDrawPMF C w hw =
      (PMF.normalize (fun idx : Fin C.length ↦ (w (generation C[idx.val]) : ℝ≥0∞))
        (sum_parentWeight_ne_zero hw) (sum_parentWeight_ne_top C w)).map
        (fun idx : Fin C.length ↦ C[idx.val]) := by rfl

/-- Pointwise PMF evaluation for `parentDrawPMF`. -/
theorem parentDrawPMF_apply (C : List PGame.{u}) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) (x : PGame.{u}) :
    parentDrawPMF C w hw x =
      (∑ idx : Fin C.length,
        ({x} : Set PGame.{u}).indicator (fun y ↦ (w (generation y) : ℝ≥0∞)) C[idx.val]) *
        (∑ idx : Fin C.length, (w (generation C[idx.val]) : ℝ≥0∞))⁻¹ := by
  classical
  rw [parentDrawPMF_def, PMF.map_apply, tsum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [PMF.normalize_apply, tsum_fintype]
  by_cases h : C[idx.val] = x
  · simp [h]
  · simp [h, Ne.symm h]

/-- Support characterization of `parentDrawPMF`. -/
theorem mem_support_parentDrawPMF_iff {C : List PGame.{u}} {w : ℕ → ℝ≥0}
    {hw : ∃ x ∈ C, 0 < w (generation x)} {x : PGame.{u}} :
    x ∈ (parentDrawPMF C w hw).support ↔
      ∃ idx : Fin C.length, C[idx.val] = x ∧ 0 < w (generation x) := by
  rw [parentDrawPMF_def, PMF.mem_support_map_iff]
  refine exists_congr fun idx ↦ ?_
  rw [PMF.mem_support_normalize_iff, ne_eq, ENNReal.coe_eq_zero, pos_iff_ne_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h2 ▸ h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm ▸ h2, h1⟩⟩

/-- Generation pushforward formula for `parentDrawPMF`. -/
theorem map_generation_parentDrawPMF_apply (C : List PGame.{u}) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) (k : ℕ) :
    ((parentDrawPMF C w hw).map generation) k =
      (∑ idx : Fin C.length, if generation C[idx.val] = k then (w k : ℝ≥0∞) else 0) *
        (∑ idx : Fin C.length, (w (generation C[idx.val]) : ℝ≥0∞))⁻¹ := by
  rw [parentDrawPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Function.comp_apply, PMF.normalize_apply, tsum_fintype]
  by_cases hk : generation C[idx.val] = k
  · simp [hk]
  · simp [hk, Ne.symm hk]

/-- Product PMF of `k` independent and identically distributed draws from `p : PMF α`. -/
def iidVecPMF {α : Type*} (p : PMF α) : (k : ℕ) → PMF (Fin k → α)
  | 0 => PMF.pure Fin.elim0
  | k + 1 => p.bind fun x ↦ (iidVecPMF p k).map (Fin.cons x)

theorem iidVecPMF_zero {α : Type*} (p : PMF α) : iidVecPMF p 0 = PMF.pure Fin.elim0 := by rfl

theorem iidVecPMF_succ {α : Type*} (p : PMF α) (k : ℕ) :
    iidVecPMF p (k + 1) = p.bind fun x ↦ (iidVecPMF p k).map (Fin.cons x) := by rfl

@[simp, grind =] theorem iidVecPMF_apply {α : Type*} (p : PMF α) (k : ℕ) (v : Fin k → α) :
    iidVecPMF p k v = ∏ i : Fin k, p (v i) := by
  classical
  induction k with
  | zero =>
    rw [iidVecPMF_zero, Fin.prod_univ_zero, PMF.pure_apply]; simp [Subsingleton.elim v Fin.elim0]
  | succ k ih =>
    rw [iidVecPMF_succ, PMF.bind_apply, Fin.prod_univ_succ, tsum_eq_single (v 0) (fun x hx ↦ ?_)]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single (Fin.tail v) (fun u hu ↦ ?_)]
      · have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
        split_ifs; rw [ih]; rfl
      · split_ifs with h
        · exact absurd (by simpa using (congrArg Fin.tail h).symm) hu
        · rfl
    · refine mul_eq_zero_of_right _ ?_
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun u ↦ ?_
      split_ifs with h
      · exact absurd (by simpa using (congrFun h 0).symm) hx
      · rfl

/-- Support characterization of `iidVecPMF`. -/
theorem mem_support_iidVecPMF_iff {α : Type*} {p : PMF α} {k : ℕ} {v : Fin k → α} :
    v ∈ (iidVecPMF p k).support ↔ ∀ i : Fin k, v i ∈ p.support := by
  simp [PMF.mem_support_iff, Finset.prod_eq_zero_iff]

/-- Distribution of a single offspring pre-game generated in one inner-loop iteration of
Algorithm 1 using literal `splitForm`. -/
def offspringPMF (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    (C : List PGame.{u}) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) : PMF PGame.{u} :=
  Dp.bind fun np ↦
    (iidVecPMF (parentDrawPMF C w hw) np).bind fun v ↦
      (Ds np).map fun s ↦
        splitForm (sortParentVec v) (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm))

theorem offspringPMF_def (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    (C : List PGame.{u}) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    offspringPMF Dp Ds C w hw =
      Dp.bind fun np ↦
        (iidVecPMF (parentDrawPMF C w hw) np).bind fun v ↦
          (Ds np).map fun s ↦
            splitForm (sortParentVec v)
              (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm)) := by rfl

/-- Pointwise evaluation formula for `offspringPMF`. -/
theorem offspringPMF_apply (Dp : PMF ℕ)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) (C : List PGame.{u}) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) (x : PGame.{u}) :
    offspringPMF Dp Ds C w hw x =
      ∑' np : ℕ, Dp np *
        ∑' v : Fin np → PGame.{u}, iidVecPMF (parentDrawPMF C w hw) np v *
          ∑ s : Fin (np + 1),
            ({x} : Set PGame.{u}).indicator (fun _ ↦ Ds np s)
              (splitForm (sortParentVec v)
                (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm))) := by
  classical
  rw [offspringPMF_def, PMF.bind_apply]
  refine tsum_congr fun np ↦ ?_
  rw [PMF.bind_apply]; congr 1
  refine tsum_congr fun v ↦ ?_
  congr 1; rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : x = splitForm (sortParentVec v)
      (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm)) <;> simp [h, eq_comm]

private theorem sortParentVec_two_zeros :
    sortParentVec (fun _ : Fin 2 ↦ (0 : PGame.{u})) = ([0, 0] : List PGame.{u}) := by
  have hlen := length_sortParentVec (fun _ : Fin 2 ↦ (0 : PGame.{u}))
  have hmem : ∀ x ∈ sortParentVec (fun _ : Fin 2 ↦ (0 : PGame.{u})), x = 0 := by
    intro x hx; obtain ⟨_, rfl⟩ := mem_sortParentVec_iff.mp hx; rfl
  match l : sortParentVec (fun _ : Fin 2 ↦ (0 : PGame.{u})) with
  | [a, b] =>
    rw [l] at hmem
    rw [hmem a (by simp), hmem b (by simp)]
  | [] | [_] | _ :: _ :: _ :: _ => rw [l] at hlen; simp at hlen

private theorem splitForm_congr_list {P₁ P₂ : List PGame.{u}} (h : P₁ = P₂)
    (s : Fin (P₁.length + 1)) :
    splitForm P₁ s = splitForm P₂ (s.cast (congrArg (fun l ↦ l.length + 1) h)) := by
  subst h; rfl

/-- Under any positive Poisson rate `lam > 0`, positive generation-`0` weight `w 0 > 0`, and split
law assigning positive mass to `s = 1` at `n_p = 2` (including both `uniformSplitPMF` and
`binomialSplitPMF`), literal `offspringPMF` from `initialClade g0Max` assigns positive probability
to a non-numeric pre-game (`{0 | 0}`). -/
theorem exists_not_isNumeric_mem_support_offspringPMF {lam : ℝ≥0} (hlam : 0 < lam) (g0Max : ℕ)
    {w : ℕ → ℝ≥0} (hw0 : 0 < w 0) {Ds : (np : ℕ) → PMF (Fin (np + 1))}
    (hDs : 0 < Ds 2 ⟨1, by decide⟩) :
    ∃ x : PGame.{u}, x ∈ (offspringPMF (poissonParentPMF lam) Ds
        (initialClade g0Max : List PGame.{u}) w
        ⟨0, zero_mem_initialClade g0Max, by simpa using hw0⟩).support ∧
      ¬ PGame.IsNumeric x := by
  let v0 : Fin 2 → PGame.{u} := fun _ ↦ 0
  have hsort : sortParentVec v0 = ([0, 0] : List PGame.{u}) := sortParentVec_two_zeros
  let s1 : Fin ((sortParentVec v0).length + 1) :=
    (⟨1, by decide⟩ : Fin 3).cast ((congrArg (· + 1) (length_sortParentVec v0)).symm)
  refine ⟨splitForm (sortParentVec v0) s1, ?_, ?_⟩
  · rw [offspringPMF_def, PMF.mem_support_bind_iff]
    refine ⟨2, ?_, ?_⟩
    · rw [PMF.mem_support_iff, poissonParentPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact div_pos (mul_pos (Real.exp_pos _) (pow_pos (NNReal.coe_pos.mpr hlam) 2)) (by norm_num)
    · rw [PMF.mem_support_bind_iff]
      refine ⟨v0, ?_, ?_⟩
      · rw [mem_support_iidVecPMF_iff]
        intro _
        rw [mem_support_parentDrawPMF_iff]
        obtain ⟨i, hi, h0eq⟩ := List.getElem_of_mem (zero_mem_initialClade.{u} g0Max)
        exact ⟨⟨i, hi⟩, h0eq, by simpa [v0] using hw0⟩
      · rw [PMF.mem_support_map_iff]
        exact ⟨⟨1, by decide⟩, pos_iff_ne_zero.mp hDs, rfl⟩
  · rw [splitForm_congr_list hsort s1]
    exact not_isNumeric_splitForm_zero_zero_one

/-- Distribution of a single offspring surreal form generated in one inner-loop iteration of
Algorithm 1 using tie-safe `numericSplitForm`. -/
def numericOffspringPMF (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    (C : List PGame.{u}) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) : PMF PGame.{u} :=
  Dp.bind fun np ↦
    (iidVecPMF (parentDrawPMF C w hw) np).bind fun v ↦
      (Ds np).map fun s ↦
        numericSplitForm (sortParentVec v)
          (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm))

theorem numericOffspringPMF_def (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    (C : List PGame.{u}) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    numericOffspringPMF Dp Ds C w hw =
      Dp.bind fun np ↦
        (iidVecPMF (parentDrawPMF C w hw) np).bind fun v ↦
          (Ds np).map fun s ↦
            numericSplitForm (sortParentVec v)
              (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm)) := by rfl

/-- Every offspring in the support of `numericOffspringPMF` is both short and numeric whenever
every member of the parent clade `C` is short and numeric. -/
theorem isShort_and_isNumeric_of_mem_support_numericOffspringPMF {Dp : PMF ℕ}
    {Ds : (np : ℕ) → PMF (Fin (np + 1))} {C : List PGame.{u}}
    (hCS : ∀ x ∈ C, PGame.IsShort x) (hCN : ∀ x ∈ C, PGame.IsNumeric x)
    {w : ℕ → ℝ≥0} {hw : ∃ x ∈ C, 0 < w (generation x)} {y : PGame.{u}}
    (hy : y ∈ (numericOffspringPMF Dp Ds C w hw).support) :
    PGame.IsShort y ∧ PGame.IsNumeric y := by
  rw [numericOffspringPMF_def, PMF.mem_support_bind_iff] at hy
  obtain ⟨np, _, hy⟩ := hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨v, hv, hy⟩ := hy
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨s, _, rfl⟩ := hy
  have hvC : ∀ i : Fin np, v i ∈ C := fun i ↦ by
    obtain ⟨idx, hidx, _⟩ := mem_support_parentDrawPMF_iff.mp (mem_support_iidVecPMF_iff.mp hv i)
    exact hidx ▸ List.getElem_mem _
  have hPS : ∀ p ∈ sortParentVec v, PGame.IsShort p := fun p hp ↦ by
    obtain ⟨i, rfl⟩ := mem_sortParentVec_iff.mp hp; exact hCS _ (hvC i)
  have hPN : ∀ p ∈ sortParentVec v, PGame.IsNumeric p := fun p hp ↦ by
    obtain ⟨i, rfl⟩ := mem_sortParentVec_iff.mp hp; exact hCN _ (hvC i)
  exact ⟨isShort_numericSplitForm hPS _,
    isNumeric_numericSplitForm hPN (pairwise_le_sortParentVec fun i ↦ hCN _ (hvC i)) _⟩

/-- `numericOffspringPMF` and `offspringPMF` induce the exact same generation distribution on `ℕ`
for every clade `C` of short pre-games. -/
theorem map_generation_numericOffspringPMF_eq (Dp : PMF ℕ)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) {C : List PGame.{u}} (hCS : ∀ x ∈ C, PGame.IsShort x)
    (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    (numericOffspringPMF Dp Ds C w hw).map generation =
      (offspringPMF Dp Ds C w hw).map generation := by
  ext k
  rw [numericOffspringPMF_def, offspringPMF_def, PMF.map_bind, PMF.map_bind, PMF.bind_apply,
    PMF.bind_apply]
  refine tsum_congr fun np ↦ congrArg (Dp np * ·) ?_
  rw [PMF.map_bind, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun v ↦ ?_
  by_cases hv0 : iidVecPMF (parentDrawPMF C w hw) np v = 0
  · simp [hv0]
  · congr 1
    have hv : v ∈ (iidVecPMF (parentDrawPMF C w hw) np).support :=
      (PMF.mem_support_iff _ _).mpr hv0
    have hvS : ∀ p ∈ sortParentVec v, PGame.IsShort p := fun p hp ↦ by
      obtain ⟨i, rfl⟩ := mem_sortParentVec_iff.mp hp
      obtain ⟨idx, hidx, _⟩ := mem_support_parentDrawPMF_iff.mp (mem_support_iidVecPMF_iff.mp hv i)
      exact hCS _ (hidx ▸ List.getElem_mem _)
    rw [PMF.map_comp, PMF.map_comp]
    have hfn : (generation ∘ fun s : Fin (np + 1) ↦
          numericSplitForm (sortParentVec v)
            (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm))) =
        (generation ∘ fun s : Fin (np + 1) ↦
          splitForm (sortParentVec v)
            (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm))) := by
      funext s; exact generation_numericSplitForm_eq hvS _
    rw [hfn]

/-- Markov kernel of one outer-loop clade step in Algorithm 1: draws `n` independent offspring
forms from `offspringPMF Dp Ds C w hw`. -/
def cladeStepPMF (n : ℕ) (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    (C : List PGame.{u}) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    PMF (Fin n → PGame.{u}) :=
  iidVecPMF (offspringPMF Dp Ds C w hw) n

theorem cladeStepPMF_def (n : ℕ) (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    (C : List PGame.{u}) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    cladeStepPMF n Dp Ds C w hw = iidVecPMF (offspringPMF Dp Ds C w hw) n := by rfl

@[simp, grind =] theorem cladeStepPMF_apply (n : ℕ) (Dp : PMF ℕ)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) (C : List PGame.{u}) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) (C' : Fin n → PGame.{u}) :
    cladeStepPMF n Dp Ds C w hw C' = ∏ j : Fin n, offspringPMF Dp Ds C w hw (C' j) := by
  rw [cladeStepPMF_def, iidVecPMF_apply]

/-- Tie-safe numeric Markov kernel of one outer-loop clade step in Algorithm 1: draws `n`
independent offspring forms from `numericOffspringPMF Dp Ds C w hw`. -/
def numericCladeStepPMF (n : ℕ) (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    (C : List PGame.{u}) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    PMF (Fin n → PGame.{u}) :=
  iidVecPMF (numericOffspringPMF Dp Ds C w hw) n

theorem numericCladeStepPMF_def (n : ℕ) (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    (C : List PGame.{u}) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    numericCladeStepPMF n Dp Ds C w hw = iidVecPMF (numericOffspringPMF Dp Ds C w hw) n := by rfl

@[simp, grind =] theorem numericCladeStepPMF_apply (n : ℕ) (Dp : PMF ℕ)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) (C : List PGame.{u}) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) (C' : Fin n → PGame.{u}) :
    numericCladeStepPMF n Dp Ds C w hw C' =
      ∏ j : Fin n, numericOffspringPMF Dp Ds C w hw (C' j) := by
  rw [numericCladeStepPMF_def, iidVecPMF_apply]

end Papers.arxiv_2504_07152
