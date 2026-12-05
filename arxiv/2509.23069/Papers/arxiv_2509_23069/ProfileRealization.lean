module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Teyssier, "Every cutoff profile is
   possible", arXiv:2509.23069, https://arxiv.org/abs/2509.23069, DOI:
   https://doi.org/10.1214/26-ejp1541. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.23069/README.md.
-/

public import Papers.arxiv_2509_23069.FITMixing

/-!
# Realization of Discrete-Time and Continuous-Time Cutoff Profiles

This module proves the discrete-time and continuous-time cutoff profile realization theorems using
fruit-inosculated-tree (FIT) Markov chains and rate-$1$ Poisson uniformization, together with an
explicit $3$-state rank-$1$-perturbation chain covering non-diverging cutoff times $t_n = 1$ and a
single-point window perturbation handling $\{0, 1\}$-valued discrete truncations.

## Main declarations

* `scaledNatProfileSupDist`, `scaledNatProfileSupDist_eq_natProfileSupDist`,
  `scaledNatProfileSupDist_triangle_of_mem_Icc`: guarded scaled discrete supremum distance
  $\sup_{c \in \mathbb{R} : t + c w \in \mathbb{N}} |d(t + c w) - p(c)|$, change-of-variables
  identification with `natProfileSupDist` when $w > 0$, and triangle inequality.
* `shortTimeStationary`, `shortTimeMatrix`, `isStochasticMatrix_shortTimeMatrix`,
  `isPrimitive_shortTimeMatrix`, `isProbDist_shortTimeStationary`,
  `isStationaryMeasure_shortTimeStationary`, `maxTvDist_shortTimeMatrix_eq_zero_of_two_le`,
  `abs_maxTvDist_shortTimeMatrix_one_sub_le`, `exists_fin_three_markovChain_shortTime_profile`:
  explicit $3$-state primitive Markov chain whose square is stationary and whose step-$1$
  worst-case total-variation distance approximates any $\alpha \in [0, 1]$.
* `truncatedDiscreteProfile`, `natProfileSupDist_truncatedDiscreteProfile_le`,
  `exists_isWeakFITParams_approx_scaledProfile`: discrete cutoff-window truncation onto
  $(t - v, t + v)$, uniform tail approximation bound $1 - p(-v / w) + p(v / w)$, and quantitative
  weak-FIT realization for $t \ge 2$.
* `exists_markovChain_seq_scaledNatProfileSupDist_tendsto`,
  `IsDiscTimeScalingTriplet.exists_markovChain_seq_tendsto`,
  `exists_markovChain_seq_stepCutoffProfile`, `exists_markovChain_seq_constTime_one`:
  realization of every discrete-time scaling triplet $(t_n, w_n, p)$ (allowing discontinuous $p$
  and non-diverging $t_n$ or $w_n$) by finite primitive Markov chains, with discontinuous and
  constant-time witnesses.
* `exists_ergodicCTMC_hasCTMCCutoffProfile`, `exists_ergodicCTMC_logisticCutoffProfile`:
  realization of every continuous-time scaling triplet $(t_n, w_n, p)$ by finite ergodic
  continuous-time Markov chain generators via rate-$1$ Poissonization, together with a logistic
  witness.

## Source correspondence

`main.tex` (`arXiv:2509.23069`):
* `\label{thm: discrete time profiles intro}` (`main.tex:383-388`) and Section 3.5 discrete-time
  realization (`main.tex:739-776`): `scaledNatProfileSupDist`,
  `scaledNatProfileSupDist_eq_natProfileSupDist`, `shortTimeStationary`, `shortTimeMatrix`,
  `exists_fin_three_markovChain_shortTime_profile`, `truncatedDiscreteProfile`,
  `natProfileSupDist_truncatedDiscreteProfile_le`, `exists_isWeakFITParams_approx_scaledProfile`,
  `exists_markovChain_seq_scaledNatProfileSupDist_tendsto`,
  `IsDiscTimeScalingTriplet.exists_markovChain_seq_tendsto`,
  `exists_markovChain_seq_stepCutoffProfile`, `exists_markovChain_seq_constTime_one`.
* `\label{thm: main theorem in simple continuous time form}` (`main.tex:370-375`) and Section 3.5
  continuous-time realization (`main.tex:780-803`):
  `exists_ergodicCTMC_hasCTMCCutoffProfile`, `exists_ergodicCTMC_logisticCutoffProfile`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open Filter Finset MeasureTheory Set ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Guarded scaled discrete profile supremum distance -/

section ScaledProfileSupDist

/-- Guarded scaled discrete uniform discrepancy
$\sup_{c \in \mathbb{R} : t + c w \in \mathbb{N}} |d(t + c w) - p(c)|$, defaulting to $0$ when the
set of differences is not bounded above. -/
noncomputable def scaledNatProfileSupDist (d : ℕ → ℝ) (t : ℕ) (w : ℝ) (p : ℝ → ℝ) : ℝ := by
  classical
  exact if BddAbove {r : ℝ | ∃ c : ℝ, ∃ m : ℕ, (t : ℝ) + c * w = (m : ℝ) ∧ r = |d m - p c|} then
    sSup {r : ℝ | ∃ c : ℝ, ∃ m : ℕ, (t : ℝ) + c * w = (m : ℝ) ∧ r = |d m - p c|}
  else 0

lemma scaledNatProfileSupDist_def (d : ℕ → ℝ) (t : ℕ) (w : ℝ) (p : ℝ → ℝ) :
    scaledNatProfileSupDist d t w p = by
      classical
      exact
        if BddAbove {r : ℝ | ∃ c : ℝ, ∃ m : ℕ, (t : ℝ) + c * w = (m : ℝ) ∧ r = |d m - p c|} then
          sSup {r : ℝ | ∃ c : ℝ, ∃ m : ℕ, (t : ℝ) + c * w = (m : ℝ) ∧ r = |d m - p c|}
        else 0 := rfl

private lemma bddAbove_scaledSet_of_mem_Icc {d : ℕ → ℝ} {p : ℝ → ℝ}
    (hd : ∀ m, d m ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (w : ℝ) :
    BddAbove {r : ℝ | ∃ c : ℝ, ∃ m : ℕ, (t : ℝ) + c * w = (m : ℝ) ∧ r = |d m - p c|} :=
  ⟨1, fun _ ⟨c, m, _, hr⟩ ↦ hr ▸ abs_sub_le_iff.mpr
    ⟨by linarith [(hd m).2, (hp c).1], by linarith [(hp c).2, (hd m).1]⟩⟩

private lemma nonempty_scaledSet (d : ℕ → ℝ) (t : ℕ) (w : ℝ) (p : ℝ → ℝ) :
    {r : ℝ | ∃ c : ℝ, ∃ m : ℕ, (t : ℝ) + c * w = (m : ℝ) ∧ r = |d m - p c|}.Nonempty :=
  ⟨|d t - p 0|, 0, t, by simp, rfl⟩

/-- `scaledNatProfileSupDist` is nonnegative everywhere. -/
theorem scaledNatProfileSupDist_nonneg (d : ℕ → ℝ) (t : ℕ) (w : ℝ) (p : ℝ → ℝ) :
    0 ≤ scaledNatProfileSupDist d t w p := by
  classical
  rw [scaledNatProfileSupDist_def]
  split_ifs
  · exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
  · exact le_rfl

/-- Change-of-variables identity: for $w > 0$,
$\sup_{c : t + c w \in \mathbb{N}} |d(t + c w) - p(c)| =
\sup_{m \in \mathbb{N}} |d(m) - p((m - t) / w)|$. -/
theorem scaledNatProfileSupDist_eq_natProfileSupDist (d : ℕ → ℝ) (t : ℕ) {w : ℝ} (hw : 0 < w)
    (p : ℝ → ℝ) :
    scaledNatProfileSupDist d t w p =
      natProfileSupDist d (fun m : ℕ ↦ p (((m : ℝ) - (t : ℝ)) / w)) := by
  classical
  have hset : {r : ℝ | ∃ c : ℝ, ∃ m : ℕ, (t : ℝ) + c * w = (m : ℝ) ∧ r = |d m - p c|} =
      Set.range (fun m : ℕ ↦ |d m - p (((m : ℝ) - (t : ℝ)) / w)|) := by
    ext r
    refine ⟨?_, ?_⟩
    · rintro ⟨c, m, hcm, rfl⟩
      have hc : c = ((m : ℝ) - (t : ℝ)) / w := (eq_div_iff hw.ne').mpr (by linarith)
      exact ⟨m, by dsimp only; rw [← hc]⟩
    · rintro ⟨m, hr⟩
      exact ⟨((m : ℝ) - (t : ℝ)) / w, m, by rw [div_mul_cancel₀ _ hw.ne', add_sub_cancel], hr.symm⟩
  rw [scaledNatProfileSupDist_def, natProfileSupDist_def, hset, sSup_range]

/-- Pointwise bound $|d(m) - p(c)| \le \mathrm{scaledNatProfileSupDist}(d, t, w, p)$ whenever
$t + c w = m$ and $d, p$ take values in $[0, 1]$. -/
theorem abs_sub_le_scaledNatProfileSupDist_of_mem_Icc {d : ℕ → ℝ} {p : ℝ → ℝ}
    (hd : ∀ m, d m ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1)
    {t m : ℕ} {w c : ℝ} (hc : (t : ℝ) + c * w = (m : ℝ)) :
    |d m - p c| ≤ scaledNatProfileSupDist d t w p := by
  classical
  have hb := bddAbove_scaledSet_of_mem_Icc hd hp t w
  rw [scaledNatProfileSupDist_def, ite_eq_left hb]
  exact le_csSup hb ⟨c, m, hc, rfl⟩

/-- Upper-bound characterization of `scaledNatProfileSupDist` for $[0, 1]$-valued profiles. -/
theorem scaledNatProfileSupDist_le_iff_of_mem_Icc {d : ℕ → ℝ} {p : ℝ → ℝ}
    (hd : ∀ m, d m ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} {w ε : ℝ} :
    scaledNatProfileSupDist d t w p ≤ ε ↔
      ∀ (c : ℝ) (m : ℕ), (t : ℝ) + c * w = (m : ℝ) → |d m - p c| ≤ ε := by
  classical
  have hb := bddAbove_scaledSet_of_mem_Icc hd hp t w
  refine ⟨fun h c m hc ↦ (abs_sub_le_scaledNatProfileSupDist_of_mem_Icc hd hp hc).trans h,
    fun h ↦ ?_⟩
  rw [scaledNatProfileSupDist_def, ite_eq_left hb]
  exact csSup_le (nonempty_scaledSet d t w p) fun _ ⟨c, m, hc, hr⟩ ↦ hr ▸ h c m hc

private lemma natProfileSupDist_triangle_of_mem_Icc {d f g : ℕ → ℝ}
    (hd : ∀ m, d m ∈ Set.Icc (0 : ℝ) 1) (hf : ∀ m, f m ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ m, g m ∈ Set.Icc (0 : ℝ) 1) :
    natProfileSupDist d g ≤ natProfileSupDist d f + natProfileSupDist f g :=
  (natProfileSupDist_le_iff_of_mem_Icc hd hg).mpr fun m ↦
    (abs_sub_le (d m) (f m) (g m)).trans (add_le_add
      (abs_sub_le_natProfileSupDist_of_mem_Icc hd hf m)
      (abs_sub_le_natProfileSupDist_of_mem_Icc hf hg m))

/-- Triangle inequality bounding `scaledNatProfileSupDist d t w p` via an intermediate
$[0, 1]$-valued discrete profile $f : \mathbb{N} \to \mathbb{R}$. -/
theorem scaledNatProfileSupDist_triangle_of_mem_Icc {d f : ℕ → ℝ} {t : ℕ} {w : ℝ} {p : ℝ → ℝ}
    (hd : ∀ m, d m ∈ Set.Icc (0 : ℝ) 1) (hf : ∀ m, f m ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1) :
    scaledNatProfileSupDist d t w p ≤
      natProfileSupDist d f + scaledNatProfileSupDist f t w p :=
  (scaledNatProfileSupDist_le_iff_of_mem_Icc hd hp).mpr fun c m hc ↦
    (abs_sub_le (d m) (f m) (p c)).trans (add_le_add
      (abs_sub_le_natProfileSupDist_of_mem_Icc hd hf m)
      (abs_sub_le_scaledNatProfileSupDist_of_mem_Icc hf hp hc))

end ScaledProfileSupDist

/-! ### 2. Short-time 3-state rank-1-perturbation chain for $t_n = 1$ -/

section ShortTimeChain

/-- Stationary distribution on `Fin 3` for the short-time rank-$1$-perturbation Markov chain with
clamped target parameter $\tilde{\alpha} = \min(\max(\alpha, \delta), 1 - \delta)$. -/
noncomputable def shortTimeStationary (α δ : ℝ) : Fin 3 → ℝ :=
  let αc := min (max α δ) (1 - δ)
  ![δ, (1 - δ) * (1 - αc), (1 - δ) * αc]

lemma shortTimeStationary_def (α δ : ℝ) :
    shortTimeStationary α δ =
      let αc := min (max α δ) (1 - δ)
      ![δ, (1 - δ) * (1 - αc), (1 - δ) * αc] := rfl

/-- Transition matrix on `Fin 3` whose rows perturb `shortTimeStationary α δ` by a rank-$1$
nilpotent correction vanishing at step $2$. -/
noncomputable def shortTimeMatrix (α δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let αc := min (max α δ) (1 - δ)
  let γ := (1 - 2 * δ) * αc
  let v : Fin 3 → ℝ := ![1 - δ, -δ, -δ]
  let w : Fin 3 → ℝ := ![0, γ, -γ]
  Matrix.of fun i j ↦ shortTimeStationary α δ j + v i * w j

lemma shortTimeMatrix_def (α δ : ℝ) :
    shortTimeMatrix α δ =
      let αc := min (max α δ) (1 - δ)
      let γ := (1 - 2 * δ) * αc
      let v : Fin 3 → ℝ := ![1 - δ, -δ, -δ]
      let w : Fin 3 → ℝ := ![0, γ, -γ]
      Matrix.of fun i j ↦ shortTimeStationary α δ j + v i * w j := rfl

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ by fin_cases i <;> assumption

private lemma vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma clamped_mem_Icc {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (α : ℝ) :
    min (max α δ) (1 - δ) ∈ Set.Icc δ (1 - δ) :=
  ⟨le_min (le_max_right α δ) (by linarith [hδ.2]), min_le_right _ _⟩

private lemma abs_clamped_sub_le {α δ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    |min (max α δ) (1 - δ) - α| ≤ δ := by
  have hhi : min (max α δ) (1 - δ) ≤ α + δ :=
    (min_le_left _ _).trans (max_le (by linarith [hδ.1]) (by linarith [hα.1]))
  have hlo : α - δ ≤ min (max α δ) (1 - δ) :=
    le_min ((by linarith [hδ.1] : α - δ ≤ α).trans (le_max_left α δ)) (by linarith [hα.2])
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- For $\delta \in (0, 1/4)$, all entries of `shortTimeMatrix α δ` are strictly positive. -/
theorem shortTimeMatrix_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (α : ℝ) (i j : Fin 3) :
    0 < shortTimeMatrix α δ i j := by
  obtain ⟨hαc_lo, hαc_hi⟩ := clamped_mem_Icc hδ α
  obtain ⟨hδ0, hδ4⟩ := hδ
  set αc := min (max α δ) (1 - δ)
  have hαc_pos : 0 < αc := hδ0.trans_le hαc_lo
  have hmid : 0 < (1 - δ) * (1 - αc) + -δ * ((1 - 2 * δ) * αc) := by
    have h1 : (1 - δ) * δ ≤ (1 - δ) * (1 - αc) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : δ * (1 - 2 * δ) * αc ≤ δ * (1 - 2 * δ) * (1 - δ) :=
      mul_le_mul_of_nonneg_left hαc_hi (mul_nonneg hδ0.le (by linarith))
    have h3 : (1 - δ) * δ - δ * (1 - 2 * δ) * (1 - δ) = 2 * δ ^ 2 * (1 - δ) := by ring
    have h4 : 0 < 2 * δ ^ 2 * (1 - δ) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hδ0)) (by linarith)
    linarith
  have hbot : 0 < (1 - δ) * αc + -δ * -((1 - 2 * δ) * αc) := by
    rw [neg_mul_neg]
    exact add_pos (mul_pos (by linarith) hαc_pos) (mul_pos hδ0 (mul_pos (by linarith) hαc_pos))
  revert i j
  refine forall_fin_three (forall_fin_three ?_ ?_ ?_)
    (forall_fin_three ?_ ?_ ?_) (forall_fin_three ?_ ?_ ?_) <;>
    (rw [shortTimeMatrix_def, shortTimeStationary_def, Matrix.of_apply]
     repeat rw [vec3_zero]
     repeat rw [vec3_one]
     repeat rw [vec3_two])
  · linarith
  · exact add_pos (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) (mul_pos (by linarith) hαc_pos))
  · rw [show (1 - δ) * αc + (1 - δ) * -((1 - 2 * δ) * αc) = 2 * δ * ((1 - δ) * αc) by ring]
    exact mul_pos (by linarith) (mul_pos (by linarith) hαc_pos)
  · linarith
  · exact hmid
  · exact hbot
  · linarith
  · exact hmid
  · exact hbot

/-- For $\delta \in (0, 1/4)$, `shortTimeMatrix α δ` is row-stochastic. -/
theorem isStochasticMatrix_shortTimeMatrix {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (α : ℝ) :
    IsStochasticMatrix (shortTimeMatrix α δ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ (shortTimeMatrix_pos hδ α i j).le, forall_fin_three ?_ ?_ ?_⟩ <;>
    (rw [shortTimeMatrix_def, shortTimeStationary_def, Fin.sum_univ_three]
     simp_rw [Matrix.of_apply, vec3_zero, vec3_one, vec3_two]; ring)

/-- For $\delta \in (0, 1/4)$, `shortTimeMatrix α δ` is primitive (all entries are positive at
step $1$). -/
theorem isPrimitive_shortTimeMatrix {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (α : ℝ) :
    (shortTimeMatrix α δ).IsPrimitive :=
  ⟨fun i j ↦ (shortTimeMatrix_pos hδ α i j).le, 1, Nat.one_pos,
    fun i j ↦ by simpa only [pow_one] using shortTimeMatrix_pos hδ α i j⟩

/-- For $\delta \in (0, 1/4)$, `shortTimeStationary α δ` is a probability distribution on
`Fin 3`. -/
theorem isProbDist_shortTimeStationary {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (α : ℝ) :
    IsProbDist (shortTimeStationary α δ) := by
  obtain ⟨hαc_lo, hαc_hi⟩ := clamped_mem_Icc hδ α
  rw [isProbDist_iff]
  refine ⟨forall_fin_three ?_ ?_ ?_, ?_⟩
  · rw [shortTimeStationary_def, vec3_zero]; exact hδ.1.le
  · rw [shortTimeStationary_def, vec3_one]
    exact mul_nonneg (by linarith [hδ.2]) (by linarith [hδ.1])
  · rw [shortTimeStationary_def, vec3_two]
    exact mul_nonneg (by linarith [hδ.2]) (hδ.1.le.trans hαc_lo)
  · rw [shortTimeStationary_def, Fin.sum_univ_three]
    simp_rw [vec3_zero, vec3_one, vec3_two]; ring

/-- `shortTimeStationary α δ` is a stationary measure for `shortTimeMatrix α δ`. -/
theorem isStationaryMeasure_shortTimeStationary (α δ : ℝ) :
    IsStationaryMeasure (shortTimeMatrix α δ) (shortTimeStationary α δ) := by
  rw [isStationaryMeasure_iff]
  refine funext (forall_fin_three ?_ ?_ ?_) <;>
    (rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three, shortTimeMatrix_def,
       shortTimeStationary_def]
     simp_rw [Matrix.of_apply, vec3_zero, vec3_one, vec3_two]; ring)

/-- Every row of `shortTimeMatrix α δ ^ 2` equals `shortTimeStationary α δ`. -/
theorem shortTimeMatrix_sq_apply (α δ : ℝ) (i k : Fin 3) :
    (shortTimeMatrix α δ ^ 2) i k = shortTimeStationary α δ k := by
  revert i k
  refine forall_fin_three (forall_fin_three ?_ ?_ ?_)
    (forall_fin_three ?_ ?_ ?_) (forall_fin_three ?_ ?_ ?_) <;>
    (rw [sq, Matrix.mul_apply, Fin.sum_univ_three, shortTimeMatrix_def, shortTimeStationary_def]
     simp_rw [Matrix.of_apply, vec3_zero, vec3_one, vec3_two]; ring)

private lemma shortTimeMatrix_pow_add_two_apply (α δ : ℝ) :
    ∀ (n : ℕ) (i k : Fin 3), (shortTimeMatrix α δ ^ (n + 2)) i k = shortTimeStationary α δ k
  | 0, i, k => shortTimeMatrix_sq_apply α δ i k
  | n + 1, i, k => by
      have hstat := congrFun ((isStationaryMeasure_iff _ _).mp
        (isStationaryMeasure_shortTimeStationary α δ)) k
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ, Matrix.mul_apply]
      simp_rw [shortTimeMatrix_pow_add_two_apply α δ n i]
      exact hstat

/-- From step $m = 2$ onward, the worst-case total-variation distance of `shortTimeMatrix α δ` to
`shortTimeStationary α δ` vanishes identically. -/
theorem maxTvDist_shortTimeMatrix_eq_zero_of_two_le (α δ : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    (shortTimeMatrix α δ).maxTvDist (shortTimeStationary α δ) m = 0 := by
  rw [Matrix.maxTvDist_eq_sup']
  have htv (i : Fin 3) :
      tvDistVec ((shortTimeMatrix α δ ^ m) i) (shortTimeStationary α δ) = 0 := by
    rw [show (shortTimeMatrix α δ ^ m) i = shortTimeStationary α δ from funext fun k ↦ by
      rw [show m = (m - 2) + 2 by omega]; exact shortTimeMatrix_pow_add_two_apply α δ (m - 2) i k,
      tvDistVec_self]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (htv i).le) ?_
  exact (htv 0).symm.le.trans (Finset.le_sup'
    (f := fun i : Fin 3 ↦ tvDistVec ((shortTimeMatrix α δ ^ m) i) (shortTimeStationary α δ))
    (Finset.mem_univ 0))

private lemma maxTvDist_mem_Icc_of_stoch {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (t : ℕ) :
    P.maxTvDist π t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P.maxTvDist_nonneg π t, Matrix.maxTvDist_le_of_forall zero_le_one
    fun _ hν ↦ tvDistVec_le_one ((hP.pow t).vecMul_isProbDist hν) hπ⟩

/-- At step $m = 0$, the worst-case total-variation distance of `shortTimeMatrix α δ` is within
$\delta$ of $1$. -/
theorem abs_maxTvDist_shortTimeMatrix_zero_sub_one_le {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (α : ℝ) :
    |(shortTimeMatrix α δ).maxTvDist (shortTimeStationary α δ) 0 - 1| ≤ δ := by
  have hπ := isProbDist_shortTimeStationary hδ α
  have hle1 := (maxTvDist_mem_Icc_of_stoch (isStochasticMatrix_shortTimeMatrix hδ α) hπ 0).2
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h0_tv : tvDistVec ((shortTimeMatrix α δ ^ 0) 0) (shortTimeStationary α δ) = 1 - δ := by
    rw [pow_zero, tvDistVec_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
      Matrix.one_apply_ne h01, Matrix.one_apply_ne h02, zero_sub, zero_sub, abs_neg, abs_neg,
      abs_of_nonneg (by linarith [hπ.le_one 0]), abs_of_nonneg (hπ.nonneg 1),
      abs_of_nonneg (hπ.nonneg 2)]
    have hsum := hπ.sum_eq_one
    rw [Fin.sum_univ_three] at hsum
    have hπ0 : shortTimeStationary α δ 0 = δ := rfl
    linarith
  have hge : 1 - δ ≤ (shortTimeMatrix α δ).maxTvDist (shortTimeStationary α δ) 0 := by
    rw [Matrix.maxTvDist_eq_sup', ← h0_tv]
    exact Finset.le_sup'
      (f := fun i : Fin 3 ↦ tvDistVec ((shortTimeMatrix α δ ^ 0) i) (shortTimeStationary α δ))
      (Finset.mem_univ 0)
  exact abs_sub_le_iff.mpr ⟨by linarith [hδ.1], by linarith⟩

/-- Explicit step-$1$ row total-variation formula for `shortTimeMatrix α δ`. -/
theorem tvDistVec_shortTimeMatrix_pow_one {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (α : ℝ)
    (i : Fin 3) :
    tvDistVec ((shortTimeMatrix α δ ^ 1) i) (shortTimeStationary α δ) =
      |(![1 - δ, -δ, -δ] : Fin 3 → ℝ) i| * ((1 - 2 * δ) * min (max α δ) (1 - δ)) := by
  obtain ⟨hαc_lo, _⟩ := clamped_mem_Icc hδ α
  set γ := (1 - 2 * δ) * min (max α δ) (1 - δ)
  have hγ_pos : 0 < γ := mul_pos (by linarith [hδ.2]) (hδ.1.trans_le hαc_lo)
  set v : Fin 3 → ℝ := ![1 - δ, -δ, -δ]
  rw [pow_one, tvDistVec_apply, Fin.sum_univ_three, shortTimeMatrix_def]
  change (1 / 2 : ℝ) * (|shortTimeStationary α δ 0 + v i * 0 - shortTimeStationary α δ 0| +
    |shortTimeStationary α δ 1 + v i * γ - shortTimeStationary α δ 1| +
    |shortTimeStationary α δ 2 + v i * -γ - shortTimeStationary α δ 2|) = |v i| * γ
  rw [mul_zero, add_zero, sub_self, abs_zero, zero_add, add_sub_cancel_left, add_sub_cancel_left,
    mul_neg, abs_neg, abs_mul, abs_of_pos hγ_pos]
  ring

/-- Exact step-$1$ worst-case total-variation distance of `shortTimeMatrix α δ`. -/
theorem maxTvDist_shortTimeMatrix_one {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (α : ℝ) :
    (shortTimeMatrix α δ).maxTvDist (shortTimeStationary α δ) 1 =
      (1 - δ) * ((1 - 2 * δ) * min (max α δ) (1 - δ)) := by
  obtain ⟨hαc_lo, _⟩ := clamped_mem_Icc hδ α
  set γ := (1 - 2 * δ) * min (max α δ) (1 - δ)
  have hγ_nn : 0 ≤ γ := (mul_pos (by linarith [hδ.2]) (hδ.1.trans_le hαc_lo)).le
  have hv_le : ∀ i : Fin 3, |(![1 - δ, -δ, -δ] : Fin 3 → ℝ) i| ≤ 1 - δ :=
    forall_fin_three
      (by change |1 - δ| ≤ 1 - δ; rw [abs_of_pos (by linarith [hδ.2])])
      (by change |-δ| ≤ 1 - δ; rw [abs_neg, abs_of_pos hδ.1]; linarith [hδ.2])
      (by change |-δ| ≤ 1 - δ; rw [abs_neg, abs_of_pos hδ.1]; linarith [hδ.2])
  rw [Matrix.maxTvDist_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [tvDistVec_shortTimeMatrix_pow_one hδ α i]
    exact mul_le_mul_of_nonneg_right (hv_le i) hγ_nn
  · have h0 := tvDistVec_shortTimeMatrix_pow_one hδ α 0
    change tvDistVec ((shortTimeMatrix α δ ^ 1) 0) (shortTimeStationary α δ) =
      |1 - δ| * γ at h0
    rw [abs_of_pos (by linarith [hδ.2])] at h0
    exact h0.symm.le.trans (Finset.le_sup'
      (f := fun i : Fin 3 ↦ tvDistVec ((shortTimeMatrix α δ ^ 1) i) (shortTimeStationary α δ))
      (Finset.mem_univ 0))

/-- For $\alpha \in [0, 1]$ and $\delta \in (0, 1/4)$, the step-$1$ worst-case total-variation
distance of `shortTimeMatrix α δ` approximates $\alpha$ within $4\delta$. -/
theorem abs_maxTvDist_shortTimeMatrix_one_sub_le {α δ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    |(shortTimeMatrix α δ).maxTvDist (shortTimeStationary α δ) 1 - α| ≤ 4 * δ := by
  obtain ⟨hαc_lo, hαc_hi⟩ := clamped_mem_Icc hδ α
  have hcl := abs_clamped_sub_le hα hδ
  rw [maxTvDist_shortTimeMatrix_one hδ α]
  set αc := min (max α δ) (1 - δ)
  have hαc_Icc : 0 ≤ αc ∧ αc ≤ 1 := ⟨hδ.1.le.trans hαc_lo, hαc_hi.trans (by linarith [hδ.1])⟩
  have h1 : |(1 - δ) * ((1 - 2 * δ) * αc) - αc| ≤ 3 * δ := by
    rw [show (1 - δ) * ((1 - 2 * δ) * αc) - αc = -(3 * δ - 2 * δ ^ 2) * αc by ring,
      neg_mul, abs_neg, abs_mul, abs_of_nonneg (by nlinarith [hδ.1, hδ.2]),
      abs_of_nonneg hαc_Icc.1]
    nlinarith [hδ.1, hδ.2, hαc_Icc.2]
  exact (abs_sub_le _ αc α).trans (by linarith)

/-- Uniform realization on $\mathbb{N}$ of any $1$-step target profile $(1, \alpha, 0, 0, \dots)$
with $\alpha \in [0, 1]$ up to arbitrary error $\eta > 0$ by a primitive $3$-state Markov chain. -/
theorem exists_fin_three_markovChain_shortTime_profile {α η : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hη : 0 < η) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (π : Fin 3 → ℝ),
      IsStochasticMatrix P ∧ P.IsPrimitive ∧ IsProbDist π ∧ IsStationaryMeasure P π ∧
        natProfileSupDist (P.maxTvDist π) (fun | 0 => 1 | 1 => α | _ + 2 => 0) ≤ η := by
  set δ := min (η / 8) (1 / 8)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hδ_le : 4 * δ ≤ η := by linarith [min_le_left (η / 8) (1 / 8)]
  refine ⟨shortTimeMatrix α δ, shortTimeStationary α δ,
    isStochasticMatrix_shortTimeMatrix hδ α, isPrimitive_shortTimeMatrix hδ α,
    isProbDist_shortTimeStationary hδ α, isStationaryMeasure_shortTimeStationary α δ, ?_⟩
  have hg_Icc : ∀ m : ℕ, (match m with | 0 => 1 | 1 => α | _ + 2 => 0) ∈ Set.Icc (0 : ℝ) 1 := by
    rintro (_ | _ | m) <;> [exact ⟨zero_le_one, le_rfl⟩; exact hα; exact ⟨le_rfl, zero_le_one⟩]
  rw [natProfileSupDist_le_iff_of_mem_Icc
    (maxTvDist_mem_Icc_of_stoch (isStochasticMatrix_shortTimeMatrix hδ α)
      (isProbDist_shortTimeStationary hδ α)) hg_Icc]
  rintro (_ | _ | m)
  · exact (abs_maxTvDist_shortTimeMatrix_zero_sub_one_le hδ α).trans (by linarith [hδ.1])
  · exact (abs_maxTvDist_shortTimeMatrix_one_sub_le hα hδ).trans hδ_le
  · rw [maxTvDist_shortTimeMatrix_eq_zero_of_two_le α δ (by omega), sub_zero, abs_zero]
    exact hη.le

end ShortTimeChain

/-! ### 3. Truncated discrete profile, FIT window realization, and discrete scaling triplets -/

section DiscreteRealization

/-- Discrete cutoff-window truncation $f_{t,w,v,p} : \mathbb{N} \to \mathbb{R}$, equal to $1$ on
$[0, t - v]$, $p((m - t) / w)$ on $(t - v, t + v)$, and $0$ on $[t + v, \infty)$. -/
noncomputable def truncatedDiscreteProfile (t : ℕ) (w v : ℝ) (p : ℝ → ℝ) (m : ℕ) : ℝ :=
  if (m : ℝ) ≤ (t : ℝ) - v then 1
  else if (m : ℝ) < (t : ℝ) + v then p (((m : ℝ) - (t : ℝ)) / w)
  else 0

lemma truncatedDiscreteProfile_def (t : ℕ) (w v : ℝ) (p : ℝ → ℝ) (m : ℕ) :
    truncatedDiscreteProfile t w v p m =
      if (m : ℝ) ≤ (t : ℝ) - v then 1
      else if (m : ℝ) < (t : ℝ) + v then p (((m : ℝ) - (t : ℝ)) / w)
      else 0 := rfl

/-- For any cutoff profile $p$, `truncatedDiscreteProfile` takes values in $[0, 1]$. -/
theorem truncatedDiscreteProfile_mem_Icc {p : ℝ → ℝ} (hp : IsCutoffProfile p)
    (t : ℕ) (w v : ℝ) (m : ℕ) :
    truncatedDiscreteProfile t w v p m ∈ Set.Icc (0 : ℝ) 1 := by
  rw [truncatedDiscreteProfile_def]
  split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact hp.mem_Icc _; exact ⟨le_rfl, zero_le_one⟩]

/-- For any cutoff profile $p$ and $w > 0$, `truncatedDiscreteProfile t w v p` is antitone on
$\mathbb{N}$. -/
theorem antitone_truncatedDiscreteProfile {p : ℝ → ℝ} (hp : IsCutoffProfile p) {w : ℝ}
    (hw : 0 < w) (t : ℕ) (v : ℝ) :
    Antitone (truncatedDiscreteProfile t w v p) := by
  intro m₁ m₂ hm
  have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  by_cases h₂_le : (m₂ : ℝ) ≤ (t : ℝ) - v
  · rw [truncatedDiscreteProfile_def t w v p m₂, ite_eq_left h₂_le,
      truncatedDiscreteProfile_def t w v p m₁, ite_eq_left (hmR.trans h₂_le)]
  · by_cases h₁_le : (m₁ : ℝ) ≤ (t : ℝ) - v
    · rw [truncatedDiscreteProfile_def t w v p m₁, ite_eq_left h₁_le]
      exact (truncatedDiscreteProfile_mem_Icc hp t w v m₂).2
    · by_cases h₂_lt : (m₂ : ℝ) < (t : ℝ) + v
      · rw [truncatedDiscreteProfile_def t w v p m₂, ite_eq_right h₂_le, ite_eq_left h₂_lt,
          truncatedDiscreteProfile_def t w v p m₁, ite_eq_right h₁_le,
          ite_eq_left (hmR.trans_lt h₂_lt)]
        exact hp.antitone (div_le_div_of_nonneg_right (sub_le_sub_right hmR _) hw.le)
      · rw [truncatedDiscreteProfile_def t w v p m₂, ite_eq_right h₂_le, ite_eq_right h₂_lt]
        exact (truncatedDiscreteProfile_mem_Icc hp t w v m₁).1

/-- Uniform truncation error bound against the unclipped scaled profile $m \mapsto p((m - t) / w)$:
$\sup_{m \in \mathbb{N}} |f(m) - p((m - t) / w)| \le 1 - p(-v / w) + p(v / w)$. -/
theorem natProfileSupDist_truncatedDiscreteProfile_le {p : ℝ → ℝ} (hp : IsCutoffProfile p)
    {w : ℝ} (hw : 0 < w) (t : ℕ) (v : ℝ) :
    natProfileSupDist (truncatedDiscreteProfile t w v p)
      (fun m : ℕ ↦ p (((m : ℝ) - (t : ℝ)) / w)) ≤ 1 - p (-v / w) + p (v / w) := by
  rw [natProfileSupDist_le_iff_of_mem_Icc (truncatedDiscreteProfile_mem_Icc hp t w v)
    (fun m ↦ hp.mem_Icc _)]
  intro m
  have hp_neg := hp.mem_Icc (-v / w)
  have hp_pos := hp.mem_Icc (v / w)
  have hp_m := hp.mem_Icc (((m : ℝ) - (t : ℝ)) / w)
  rw [truncatedDiscreteProfile_def]
  split_ifs with hle hlt
  · have hmon := hp.antitone (div_le_div_of_nonneg_right (by linarith) hw.le :
      ((m : ℝ) - (t : ℝ)) / w ≤ -v / w)
    rw [abs_of_nonneg (by linarith [hp_m.2])]; linarith [hp_pos.1]
  · rw [sub_self, abs_zero]; linarith [hp_neg.2, hp_pos.1]
  · have hmon := hp.antitone (div_le_div_of_nonneg_right (by linarith) hw.le :
      v / w ≤ ((m : ℝ) - (t : ℝ)) / w)
    rw [zero_sub, abs_neg, abs_of_nonneg hp_m.1]; linarith [hp_neg.2]

private lemma exists_boundedWindowProfile_approx_truncated {t : ℕ} {w v δ : ℝ} {p : ℝ → ℝ}
    (ht : 2 ≤ t) (hw : 0 < w) (hv0 : 0 < v) (hvt : v ≤ (t : ℝ) / 5) (hp : IsCutoffProfile p)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ g : ℕ → ℝ, IsBoundedWindowProfile g ∧
      natProfileSupDist g (truncatedDiscreteProfile t w v p) ≤ δ := by
  classical
  set f := truncatedDiscreteProfile t w v p
  have hf_app (m : ℕ) : f m = if (m : ℝ) ≤ (t : ℝ) - v then 1
      else if (m : ℝ) < (t : ℝ) + v then p (((m : ℝ) - (t : ℝ)) / w) else 0 := rfl
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have hf_anti : Antitone f := antitone_truncatedDiscreteProfile hp hw t v
  have hf_Icc : ∀ m, f m ∈ Set.Icc (0 : ℝ) 1 := truncatedDiscreteProfile_mem_Icc hp t w v
  have hf0 : f 0 = 1 := by rw [hf_app, ite_eq_left (by push_cast; linarith)]
  have hf1 : f 1 = 1 := by rw [hf_app, ite_eq_left (by push_cast; linarith)]
  have hf_end : f (2 * t) = 0 := by
    rw [hf_app, ite_eq_right (by push_cast; linarith), ite_eq_right (by push_cast; linarith)]
  by_cases hmid : ∃ tm : ℕ, 0 < f tm ∧ f tm < 1
  · have hcand : IsBoundedWindowCandidate f :=
      isBoundedWindowCandidate_iff_exists.mpr ⟨hf_anti, hf_Icc, hf0, hmid, ⟨2 * t, hf_end⟩⟩
    refine ⟨f, ⟨hcand, ?_⟩, by rw [natProfileSupDist_self]; exact hδ.1.le⟩
    set L := plateauEnd f
    set M := supportEnd f
    have hL_gt : (t : ℝ) - v < ((L + 1 : ℕ) : ℝ) := by
      by_contra! hle
      have h1 : f (L + 1) = 1 := by rw [hf_app, ite_eq_left hle]
      exact (lt_one_of_plateauEnd_lt hcand (Nat.lt_succ_self L)).ne h1
    have hM_lt : (M : ℝ) < (t : ℝ) + v := by
      by_contra! hge
      have h0 : f M = 0 := by
        rw [hf_app, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hge)]
      exact (apply_supportEnd_pos hcand).ne' h0
    rcases lt_or_ge v 1 with hv1 | hv1
    · have ht1_eq : f (t - 1) = 1 := by
        rw [hf_app, ite_eq_left (by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith)]
      have hL_ge : t - 1 ≤ L := by
        by_contra hlt
        linarith [lt_one_of_plateauEnd_lt hcand (Nat.lt_succ_self L),
          hf_anti (show L + 1 ≤ t - 1 by omega)]
      have hlt_nat : M < t + 1 := by
        exact_mod_cast (show (M : ℝ) < ((t + 1 : ℕ) : ℝ) by push_cast; linarith)
      rw [windowLength_def]; omega
    · have hML : M < 2 * L := by
        exact_mod_cast (show (M : ℝ) < 2 * (L : ℝ) by push_cast at hL_gt; linarith)
      rw [windowLength_def]; omega
  · push Not at hmid
    have hf_01 (m : ℕ) : f m = 0 ∨ f m = 1 := by
      rcases eq_or_lt_of_le (hf_Icc m).1 with h0 | hpos
      · exact Or.inl h0.symm
      · exact Or.inr (le_antisymm (hf_Icc m).2 (hmid m hpos))
    let S₁ : Set ℕ := {m : ℕ | f m = 1}
    have hS_bdd : BddAbove S₁ := ⟨2 * t, fun m (hm : f m = 1) ↦ by
      by_contra hgt; linarith [hf_anti (show 2 * t ≤ m by omega)]⟩
    set L₀ := sSup S₁
    have h1_le_L₀ : 1 ≤ L₀ := le_csSup hS_bdd hf1
    have hf_L₀ : f L₀ = 1 := Nat.sSup_mem ⟨1, hf1⟩ hS_bdd
    have hf_eq_one_of_le {m : ℕ} (hm : m ≤ L₀) : f m = 1 :=
      le_antisymm (hf_Icc m).2 (hf_L₀ ▸ hf_anti hm)
    have hf_eq_zero_of_gt {m : ℕ} (hm : L₀ < m) : f m = 0 :=
      (hf_01 m).resolve_right fun h1 ↦ hm.not_ge (le_csSup hS_bdd h1)
    let g : ℕ → ℝ := fun m ↦ if m = L₀ + 1 then δ else f m
    have hg_Icc (m : ℕ) : g m ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [g]; split_ifs <;> [exact ⟨hδ.1.le, hδ.2.le⟩; exact hf_Icc m]
    have hg_anti : Antitone g := by
      intro m₁ m₂ hm; dsimp only [g]; split_ifs with h2 h1 h1
      · exact le_rfl
      · rw [hf_eq_one_of_le (by omega)]; exact hδ.2.le
      · rw [hf_eq_zero_of_gt (by omega)]; exact hδ.1.le
      · exact hf_anti hm
    have hg_cand : IsBoundedWindowCandidate g := isBoundedWindowCandidate_iff_exists.mpr
      ⟨hg_anti, hg_Icc, by dsimp only [g]; rw [ite_eq_right (by omega)]; exact hf0,
        ⟨L₀ + 1, by dsimp only [g]; rw [ite_eq_left rfl]; exact ⟨hδ.1, hδ.2⟩⟩,
        ⟨L₀ + 2, by
          dsimp only [g]; rw [ite_eq_right (by omega)]; exact hf_eq_zero_of_gt (by omega)⟩⟩
    have hL_g : plateauEnd g = L₀ := (plateauEnd_eq_iff hg_cand).mpr (by
      dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_left rfl]; exact ⟨hf_L₀, hδ.2⟩)
    have hM_g : supportEnd g = L₀ + 1 := (supportEnd_eq_iff hg_cand).mpr (by
      dsimp only [g]; rw [ite_eq_left rfl, ite_eq_right (by omega)]
      exact ⟨hδ.1, hf_eq_zero_of_gt (by omega)⟩)
    refine ⟨g, ⟨hg_cand, by rw [windowLength_def, hM_g, hL_g]; omega⟩,
      (natProfileSupDist_le_iff_of_mem_Icc hg_Icc hf_Icc).mpr fun m ↦ ?_⟩
    dsimp only [g]; split_ifs with hm
    · rw [hm, hf_eq_zero_of_gt (Nat.lt_succ_self L₀), sub_zero, abs_of_pos hδ.1]
    · rw [sub_self, abs_zero]; exact hδ.1.le

/-- Quantitative weak-FIT discrete realization helper for $t \ge 2$ and $0 < v \le t / 5$:
produces $(k, \ell, \rho, \varepsilon)$ with linear error $(16\ell_0 + 8)\varepsilon \le \eta / 2$
approximating $m \mapsto p((m - t) / w)$ within $\eta / 2 + (1 - p(-v / w) + p(v / w))$ by
`fitTargetProfile` and within $\eta + (1 - p(-v / w) + p(v / w))$ by `fitMaxTvDist`. -/
theorem exists_isWeakFITParams_approx_scaledProfile {t : ℕ} {w v η : ℝ} {p : ℝ → ℝ}
    (ht : 2 ≤ t) (hw : 0 < w) (hv0 : 0 < v) (hvt : v ≤ (t : ℝ) / 5) (hp : IsCutoffProfile p)
    (hη : 0 < η) :
    ∃ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ),
      IsWeakFITParams k ℓ ρ ∧ ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8)) ∧
        (16 * (ℓ 0 : ℝ) + 8) * ε ≤ η / 2 ∧
        natProfileSupDist (fun m : ℕ ↦ fitTargetProfile k ℓ ρ (m : ℝ))
          (fun m : ℕ ↦ p (((m : ℝ) - (t : ℝ)) / w)) ≤
            η / 2 + (1 - p (-v / w) + p (v / w)) ∧
        scaledNatProfileSupDist (fitMaxTvDist k ℓ ρ ε) t w p ≤
          η + (1 - p (-v / w) + p (v / w)) := by
  have hδ : min (1 / 2) (η / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (half_pos hη), (min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨g, hg_prof, hg_dist⟩ := exists_boundedWindowProfile_approx_truncated ht hw hv0 hvt hp hδ
  obtain ⟨k, ℓ, ρ, hW, -, hfeq⟩ := exists_isWeakFITParams_fitTargetProfile_eq hg_prof
  set ε := min (1 / (16 * (ℓ 0 : ℝ) + 16)) ((η / 2) / (16 * (ℓ 0 : ℝ) + 8))
  have hden8 : (0 : ℝ) < 8 * (ℓ 0 : ℝ) + 8 := by positivity
  have hden16 : (0 : ℝ) < 16 * (ℓ 0 : ℝ) + 8 := by positivity
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (half_pos hη) hden16)
  have hε_lt : ε < 1 / (8 * (ℓ 0 : ℝ) + 8) :=
    (min_le_left _ _).trans_lt (one_div_lt_one_div_of_lt hden8
      (by linarith [Nat.cast_nonneg (α := ℝ) (ℓ 0)]))
  have hε8 : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8)) := ⟨hε_pos, hε_lt⟩
  have hlin_le : (16 * (ℓ 0 : ℝ) + 8) * ε ≤ η / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hden16.le).trans_eq
      (mul_div_cancel₀ _ hden16.ne')
  have hF_Icc (m : ℕ) : fitTargetProfile k ℓ ρ (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    fitTargetProfile_mem_Icc hW (m : ℝ)
  have hp_Icc (m : ℕ) : p (((m : ℝ) - (t : ℝ)) / w) ∈ Set.Icc (0 : ℝ) 1 := hp.mem_Icc _
  have hF_dist : natProfileSupDist (fun m : ℕ ↦ fitTargetProfile k ℓ ρ (m : ℝ))
      (fun m : ℕ ↦ p (((m : ℝ) - (t : ℝ)) / w)) ≤ η / 2 + (1 - p (-v / w) + p (v / w)) := by
    rw [show (fun m : ℕ ↦ fitTargetProfile k ℓ ρ (m : ℝ)) = g from funext fun m ↦ (hfeq m).symm]
    exact (natProfileSupDist_triangle_of_mem_Icc hg_prof.1.2.1
      (truncatedDiscreteProfile_mem_Icc hp t w v) hp_Icc).trans
      (add_le_add (hg_dist.trans (min_le_right _ _))
        (natProfileSupDist_truncatedDiscreteProfile_le hp hw t v))
  have hε2 : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨hε_pos, hε_lt.trans_le ((one_div_le_one_div hden8 (by norm_num)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) (ℓ 0)]))⟩
  have hd_Icc (m : ℕ) : fitMaxTvDist k ℓ ρ ε m ∈ Set.Icc (0 : ℝ) 1 := by
    rw [fitMaxTvDist_eq_maxTvDist]
    exact maxTvDist_mem_Icc_of_stoch (isStochasticMatrix_fitMatrix hW hε2)
      (isProbDist_fitStationary k ℓ ρ ε) m
  have hdF_dist : natProfileSupDist (fitMaxTvDist k ℓ ρ ε)
      (fun m : ℕ ↦ fitTargetProfile k ℓ ρ (m : ℝ)) ≤ η / 2 :=
    (natProfileSupDist_le_iff_of_mem_Icc hd_Icc hF_Icc).mpr fun m ↦
      (abs_fitMaxTvDist_sub_fitTargetProfile_le_linear hW hε8 m).trans hlin_le
  refine ⟨k, ℓ, ρ, ε, hW, hε8, hlin_le, hF_dist, ?_⟩
  rw [scaledNatProfileSupDist_eq_natProfileSupDist _ t hw p]
  exact (natProfileSupDist_triangle_of_mem_Icc hd_Icc hF_Icc hp_Icc).trans
    ((add_le_add hdF_dist hF_dist).trans_eq (by ring))

private lemma intermediate_window_tendsto {T w : ℕ → ℝ} {p : ℝ → ℝ}
    (hT : ∀ n, 0 < T n) (hw : ∀ n, 0 < w n)
    (hwT : Tendsto (fun n ↦ w n / T n) atTop (𝓝 0)) (hp : IsCutoffProfile p) :
    let v : ℕ → ℝ := fun n ↦ w n * (T n / w n) ^ (1 / 8 : ℝ)
    (∀ n, 0 < v n) ∧
      (∀ᶠ n in atTop, v n ≤ T n / 5) ∧
      Tendsto (fun n ↦ (1 / 2 : ℝ) ^ n + (1 - p (-v n / w n) + p (v n / w n))) atTop (𝓝 0) := by
  intro v
  have hv_pos (n : ℕ) : 0 < v n :=
    mul_pos (hw n) (Real.rpow_pos_of_pos (div_pos (hT n) (hw n)) _)
  have hvT_lim : Tendsto (fun n ↦ v n / T n) atTop (𝓝 0) := by
    have hcont : Continuous fun x : ℝ ↦ x ^ (7 / 8 : ℝ) :=
      Real.continuous_rpow_const (by norm_num)
    have h0 : Tendsto (fun n ↦ (w n / T n) ^ (7 / 8 : ℝ)) atTop (𝓝 0) := by
      have hc := (hcont.tendsto 0).comp hwT
      rw [Real.zero_rpow (by norm_num)] at hc
      exact hc.congr fun _ ↦ rfl
    refine h0.congr fun n ↦ ?_
    have hr_pos : 0 < w n / T n := div_pos (hw n) (hT n)
    dsimp only [v]
    calc (w n / T n) ^ (7 / 8 : ℝ)
        = (w n / T n) ^ ((1 : ℝ) + -(1 / 8 : ℝ)) := by norm_num
      _ = (w n / T n) ^ (1 : ℝ) * (w n / T n) ^ (-(1 / 8 : ℝ)) :=
          Real.rpow_add hr_pos 1 (-(1 / 8 : ℝ))
      _ = (w n / T n) * (T n / w n) ^ (1 / 8 : ℝ) := by
          rw [Real.rpow_one, Real.rpow_neg hr_pos.le, ← Real.inv_rpow hr_pos.le, inv_div]
      _ = w n * (T n / w n) ^ (1 / 8 : ℝ) / T n := by ring
  have hev : ∀ᶠ n in atTop, v n ≤ T n / 5 := by
    filter_upwards [hvT_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5))] with n hn
    linarith [(div_lt_iff₀ (hT n)).mp hn]
  have hTw_top : Tendsto (fun n ↦ T n / w n) atTop atTop := by
    have hnhds : Tendsto (fun n ↦ w n / T n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hwT, Eventually.of_forall fun n ↦ div_pos (hw n) (hT n)⟩
    exact (tendsto_inv_nhdsGT_zero.comp hnhds).congr fun n ↦ inv_div (w n) (T n)
  have hvw_top : Tendsto (fun n ↦ v n / w n) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hTw_top).congr fun n ↦
      (mul_div_cancel_left₀ _ (hw n).ne').symm
  have hvw_bot : Tendsto (fun n ↦ -v n / w n) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hvw_top).congr fun n ↦ (neg_div (w n) (v n)).symm
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htail : Tendsto (fun n ↦ 1 - p (-v n / w n) + p (v n / w n)) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hp.tendsto_atBot.comp hvw_bot)).add
      (hp.tendsto_atTop.comp hvw_top)
    rw [sub_self, add_zero] at h1
    exact h1
  exact ⟨hv_pos, hev, by simpa only [add_zero] using hpow.add htail⟩

/-- **Discrete-time cutoff profile realization**: for any sequence of positive integers
$t_n \ge 1$, positive windows $w_n > 0$ satisfying $w_n / t_n \to 0$, and (not necessarily
continuous) cutoff profile $p$, there exists a sequence of finite primitive row-stochastic Markov
chains $(S_n, P_n, \pi_n)$ such that
$\sup_{c \in \mathbb{R} : t_n + c w_n \in \mathbb{N}} |\mathrm{d}^{(n)}(t_n + c w_n) - p(c)| \to 0$.
-/
theorem exists_markovChain_seq_scaledNatProfileSupDist_tendsto {t : ℕ → ℕ} {w : ℕ → ℝ}
    {p : ℝ → ℝ} (ht : ∀ n, 1 ≤ t n) (hw : ∀ n, 0 < w n)
    (hwt : Tendsto (fun n ↦ w n / (t n : ℝ)) atTop (𝓝 0)) (hp : IsCutoffProfile p) :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, (P n).IsPrimitive) ∧
        (∀ n, IsProbDist (π n)) ∧ (∀ n, IsStationaryMeasure (P n) (π n)) ∧
        Tendsto (fun n ↦ scaledNatProfileSupDist ((P n).maxTvDist (π n)) (t n) (w n) p)
          atTop (𝓝 0) := by
  classical
  have ht_pos (n : ℕ) : (0 : ℝ) < (t n : ℝ) := Nat.cast_pos.mpr (ht n)
  let v : ℕ → ℝ := fun n ↦ w n * ((t n : ℝ) / w n) ^ (1 / 8 : ℝ)
  obtain ⟨hv_pos, hev_vt, herr_lim⟩ := intermediate_window_tendsto ht_pos hw hwt hp
  let η : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hη_pos (n : ℕ) : 0 < η n := pow_pos (by norm_num) n
  have hex (n : ℕ) :
      ∃ (Sn : Type) (_ : Fintype Sn) (_ : DecidableEq Sn) (_ : Nonempty Sn)
        (Pn : Matrix Sn Sn ℝ) (πn : Sn → ℝ),
        IsStochasticMatrix Pn ∧ Pn.IsPrimitive ∧ IsProbDist πn ∧ IsStationaryMeasure Pn πn ∧
          (v n ≤ (t n : ℝ) / 5 →
            scaledNatProfileSupDist (Pn.maxTvDist πn) (t n) (w n) p ≤
              η n + (1 - p (-v n / w n) + p (v n / w n))) := by
    by_cases hvn : v n ≤ (t n : ℝ) / 5
    · rcases eq_or_lt_of_le (ht n) with ht1 | ht2
      · obtain ⟨Pn, πn, hSt, hPr, hPb, hStat, hsup⟩ :=
          exists_fin_three_markovChain_shortTime_profile (hp.mem_Icc 0) (hη_pos n)
        refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, Pn, πn, hSt, hPr, hPb, hStat,
          fun _ ↦ ?_⟩
        have ht1' : t n = 1 := ht1.symm
        have hv_lt1 : v n < 1 := by
          have : (t n : ℝ) = 1 := by exact_mod_cast ht1'
          linarith
        have htrunc_eq : truncatedDiscreteProfile 1 (w n) (v n) p =
            (fun | 0 => 1 | 1 => p 0 | _ + 2 => 0) := by
          ext m; rcases m with _ | _ | m
          · rw [truncatedDiscreteProfile_def, ite_eq_left (by push_cast; linarith [hv_lt1])]
          · rw [truncatedDiscreteProfile_def, ite_eq_right (by push_cast; linarith [hv_pos n]),
              ite_eq_left (by push_cast; linarith [hv_pos n])]
            simp
          · rw [truncatedDiscreteProfile_def, ite_eq_right (by push_cast; linarith [hv_pos n]),
              ite_eq_right (by push_cast; linarith [hv_lt1])]
        rw [ht1', scaledNatProfileSupDist_eq_natProfileSupDist _ 1 (hw n) p]
        refine (natProfileSupDist_triangle_of_mem_Icc (maxTvDist_mem_Icc_of_stoch hSt hPb)
          (truncatedDiscreteProfile_mem_Icc hp 1 (w n) (v n))
          (fun m ↦ hp.mem_Icc (((m : ℝ) - (1 : ℕ)) / w n))).trans ?_
        exact add_le_add (htrunc_eq.symm ▸ hsup)
          (natProfileSupDist_truncatedDiscreteProfile_le hp (hw n) 1 (v n))
      · obtain ⟨k, ℓ, ρ, ε, hW, hε8, -, -, hsc⟩ :=
          exists_isWeakFITParams_approx_scaledProfile ht2 (hw n) (hv_pos n) hvn hp (hη_pos n)
        have hε2 : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
          ⟨hε8.1, hε8.2.trans_le ((one_div_le_one_div (by positivity) (by norm_num)).mpr
            (by linarith [Nat.cast_nonneg (α := ℝ) (ℓ 0)]))⟩
        refine ⟨FITState k ℓ, inferInstance, inferInstance, inferInstance,
          fitMatrix k ℓ ρ ε, fitStationary k ℓ ρ ε,
          isStochasticMatrix_fitMatrix hW hε2, isPrimitive_fitMatrix hW hε2,
          isProbDist_fitStationary k ℓ ρ ε, isStationaryMeasure_fitStationary hW hε2, fun _ ↦ ?_⟩
        rwa [funext (fitMaxTvDist_eq_maxTvDist k ℓ ρ ε)] at hsc
    · have hδ0 : (1 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
      exact ⟨Fin 3, inferInstance, inferInstance, inferInstance,
        shortTimeMatrix (1 / 2) (1 / 8), shortTimeStationary (1 / 2) (1 / 8),
        isStochasticMatrix_shortTimeMatrix hδ0 _, isPrimitive_shortTimeMatrix hδ0 _,
        isProbDist_shortTimeStationary hδ0 _, isStationaryMeasure_shortTimeStationary _ _,
        fun hv_abs ↦ absurd hv_abs hvn⟩
  choose S instFin instDec instNe P π hSt hPr hPb hStat hbd using hex
  refine ⟨S, instFin, instDec, instNe, P, π, hSt, hPr, hPb, hStat,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
      (Eventually.of_forall fun n ↦ scaledNatProfileSupDist_nonneg _ _ _ _) ?_⟩
  filter_upwards [hev_vt] with n hn using hbd n hn

/-- Bundled corollary of `exists_markovChain_seq_scaledNatProfileSupDist_tendsto` consuming a
discrete-time scaling triplet `IsDiscTimeScalingTriplet t w p`. -/
theorem IsDiscTimeScalingTriplet.exists_markovChain_seq_tendsto {t : ℕ → ℕ} {w : ℕ → ℝ}
    {p : ℝ → ℝ} (h : IsDiscTimeScalingTriplet t w p) :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, (P n).IsPrimitive) ∧
        (∀ n, IsProbDist (π n)) ∧ (∀ n, IsStationaryMeasure (P n) (π n)) ∧
        Tendsto (fun n ↦ scaledNatProfileSupDist ((P n).maxTvDist (π n)) (t n) (w n) p)
          atTop (𝓝 0) :=
  exists_markovChain_seq_scaledNatProfileSupDist_tendsto h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Intended-domain discontinuous witness: `stepCutoffProfile` with $t_n = n + 1$ and $w_n = 1$ is
uniformly realized along $t_n + c w_n \in \mathbb{N}$ by finite primitive Markov chains. -/
theorem exists_markovChain_seq_stepCutoffProfile :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, (P n).IsPrimitive) ∧
        (∀ n, IsProbDist (π n)) ∧ (∀ n, IsStationaryMeasure (P n) (π n)) ∧
        Tendsto (fun n ↦ scaledNatProfileSupDist ((P n).maxTvDist (π n)) (n + 1) 1
          stepCutoffProfile) atTop (𝓝 0) :=
  isDiscTimeScalingTriplet_stepCutoffProfile.exists_markovChain_seq_tendsto

/-- Intended-domain non-diverging cutoff-time witness: the constant scale $t_n = 1$ with shrinking
window $w_n = 2^{-n}$ and `logisticCutoffProfile` is realized by finite primitive Markov chains. -/
theorem exists_markovChain_seq_constTime_one :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, (P n).IsPrimitive) ∧
        (∀ n, IsProbDist (π n)) ∧ (∀ n, IsStationaryMeasure (P n) (π n)) ∧
        Tendsto (fun n ↦ scaledNatProfileSupDist ((P n).maxTvDist (π n)) 1 ((2⁻¹ : ℝ) ^ n)
          logisticCutoffProfile) atTop (𝓝 0) := by
  refine exists_markovChain_seq_scaledNatProfileSupDist_tendsto (fun _ ↦ le_rfl)
    (fun _ ↦ by positivity) ?_ isContCutoffProfile_logisticCutoffProfile.isCutoffProfile
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1))

end DiscreteRealization

/-! ### 4. Continuous-time scaling triplet realization via rate-1 Poissonization -/

section ContinuousRealization

private lemma hasSum_poisson_weights (s : ℝ) :
    HasSum (fun m : ℕ ↦ Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) 1 := by
  have hexp : HasSum (fun m : ℕ ↦ s ^ m / (m.factorial : ℝ)) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) s).congr_fun fun _ ↦ by
      simp [div_eq_inv_mul]
  have hm := hexp.mul_left (Real.exp (-s))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm

private lemma poisson_weight_nonneg {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    0 ≤ Real.exp (-s) * (s ^ m / (m.factorial : ℝ)) :=
  mul_nonneg (Real.exp_pos (-s)).le (div_nonneg (pow_nonneg hs m) (Nat.cast_nonneg _))

private lemma summable_poisson_tail (s u : ℝ) (hs : 0 ≤ s) :
    Summable fun m : ℕ ↦
      if u ≤ |(m : ℝ) - s| then Real.exp (-s) * (s ^ m / (m.factorial : ℝ)) else 0 :=
  Summable.of_nonneg_of_le
    (fun m ↦ by split_ifs <;> [exact poisson_weight_nonneg hs m; exact le_rfl])
    (fun m ↦ by split_ifs <;> [exact le_rfl; exact poisson_weight_nonneg hs m])
    (hasSum_poisson_weights s).summable

private lemma abs_ctmcMaxTvDist_fitMatrix_sub_le {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}
    {ε s u q δ η E : ℝ} {g : ℕ → ℝ} (hW : IsWeakFITParams k ℓ ρ)
    (hε8 : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8)))
    (hlin : (16 * (ℓ 0 : ℝ) + 8) * ε ≤ η / 2)
    (hs0 : 0 ≤ s) (hu : 0 < u) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ m, g m ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hηE : η / 2 ≤ E)
    (hF_sup : natProfileSupDist (fun m : ℕ ↦ fitTargetProfile k ℓ ρ (m : ℝ)) g ≤ E - η / 2)
    (hd_sup : natProfileSupDist (fitMaxTvDist k ℓ ρ ε) g ≤ E)
    (hwin : ∀ {m : ℕ}, |(m : ℝ) - s| < u → |g m - q| ≤ δ) :
    |(fitMatrix k ℓ ρ ε - 1).ctmcMaxTvDist (fitStationary k ℓ ρ ε) s - q| ≤
      δ + E + s / u ^ 2 := by
  have hε2 : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨hε8.1, hε8.2.trans_le ((one_div_le_one_div (by positivity) (by norm_num)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) (ℓ 0)]))⟩
  set P := fitMatrix k ℓ ρ ε
  set π := fitStationary k ℓ ρ ε
  have hP_stoch := isStochasticMatrix_fitMatrix hW hε2
  have hπ_prob := isProbDist_fitStationary k ℓ ρ ε
  have hd_Icc (m : ℕ) : P.maxTvDist π m ∈ Set.Icc (0 : ℝ) 1 :=
    maxTvDist_mem_Icc_of_stoch hP_stoch hπ_prob m
  let wp : ℕ → ℝ := fun m ↦ Real.exp (-s) * (s ^ m / (m.factorial : ℝ))
  let tp : ℕ → ℝ := fun m ↦ if u ≤ |(m : ℝ) - s| then wp m else 0
  have hwp_sum : HasSum wp 1 := hasSum_poisson_weights s
  have htp_summable : Summable tp := summable_poisson_tail s u hs0
  have htp_le : ∑' m, tp m ≤ s / u ^ 2 := tsum_poisson_tail_le_div_sq hs0 hu
  have hhi : (P - 1).ctmcMaxTvDist π s ≤ q + (δ + E + s / u ^ 2) := by
    set A := q + δ + E
    have hA_nn : 0 ≤ A := by dsimp only [A]; linarith [hq.1]
    have hpt (m : ℕ) : wp m * P.maxTvDist π m ≤ wp m * A + tp m := by
      have hwp_nn : 0 ≤ wp m := poisson_weight_nonneg hs0 m
      dsimp only [tp]
      split_ifs with htail
      · calc wp m * P.maxTvDist π m ≤ wp m * 1 := mul_le_mul_of_nonneg_left (hd_Icc m).2 hwp_nn
          _ ≤ wp m * A + wp m := by nlinarith
      · rw [add_zero]
        refine mul_le_mul_of_nonneg_left ?_ hwp_nn
        have h1 : |P.maxTvDist π m - g m| ≤ E := by
          have hle := abs_sub_le_natProfileSupDist_of_mem_Icc hd_Icc hg m
          have hd_sup' := hd_sup
          rw [funext (fitMaxTvDist_eq_maxTvDist k ℓ ρ ε)] at hd_sup'
          exact hle.trans hd_sup'
        have h2 := hwin (not_le.mp htail)
        dsimp only [A]
        linarith [(abs_sub_le_iff.mp h1).1, (abs_sub_le_iff.mp h2).1]
    have hmaj_sum : Summable (fun m ↦ wp m * A + tp m) :=
      (hwp_sum.summable.mul_right A).add htp_summable
    have htsum_le : (P - 1).ctmcMaxTvDist π s ≤ A + s / u ^ 2 :=
      (ctmcMaxTvDist_sub_one_le_tsum hP_stoch π hs0).trans
        (((summable_poisson_maxTvDist_sub_one hP_stoch π hs0).tsum_le_tsum hpt hmaj_sum).trans
          (by rw [(hwp_sum.summable.mul_right A).tsum_add htp_summable,
                (hwp_sum.mul_right A).tsum_eq, one_mul]
              exact add_le_add le_rfl htp_le))
    dsimp only [A] at htsum_le; linarith
  have hlo : q - (δ + E + s / u ^ 2) ≤ (P - 1).ctmcMaxTvDist π s := by
    set B := q - δ - E
    have hpt (m : ℕ) : wp m * B - tp m ≤ wp m * (π .fruit - (P ^ m) (.trunk 0) .fruit) := by
      have hwp_nn : 0 ≤ wp m := poisson_weight_nonneg hs0 m
      have hfr_lb : fitTargetProfile k ℓ ρ (m : ℝ) - η / 2 ≤
          π .fruit - (P ^ m) (.trunk 0) .fruit := by
        have hbase := fitTargetProfile_sub_linear_le_fitStationary_sub_pow_fruit hW hε8 m
        nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ 0), hε8.1]
      dsimp only [tp]
      split_ifs with htail
      · rw [show wp m * B - wp m = wp m * (B - 1) by ring]
        refine mul_le_mul_of_nonneg_left ?_ hwp_nn
        dsimp only [B]
        linarith [(fitTargetProfile_mem_Icc hW (m : ℝ)).1, hq.2]
      · rw [sub_zero]
        refine mul_le_mul_of_nonneg_left ?_ hwp_nn
        have h1 : |fitTargetProfile k ℓ ρ (m : ℝ) - g m| ≤ E - η / 2 :=
          (abs_sub_le_natProfileSupDist_of_mem_Icc
            (fun r ↦ fitTargetProfile_mem_Icc hW (r : ℝ)) hg m).trans hF_sup
        have h2 := hwin (not_le.mp htail)
        dsimp only [B]
        linarith [(abs_sub_le_iff.mp h1).2, (abs_sub_le_iff.mp h2).2]
    have hmin_sum : Summable (fun m ↦ wp m * B - tp m) :=
      (hwp_sum.summable.mul_right B).sub htp_summable
    have htsum_ge : B - s / u ^ 2 ≤ (P - 1).ctmcMaxTvDist π s := by
      have h1 : B - ∑' m, tp m ≤ ∑' m, (wp m * B - tp m) := by
        rw [(hwp_sum.summable.mul_right B).tsum_sub htp_summable,
          (hwp_sum.mul_right B).tsum_eq, one_mul]
      exact (sub_le_sub_left htp_le B).trans (h1.trans
        ((hmin_sum.tsum_le_tsum hpt
          (summable_poisson_sub_apply P π (.trunk 0) .fruit s)).trans
          (tsum_poisson_sub_apply_le_ctmcMaxTvDist_sub_one hP_stoch hπ_prob (.trunk 0) .fruit hs0)))
    dsimp only [B] at htsum_ge; linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma poisson_scaling_asymptotics {t w : ℕ → ℝ} {p : ℝ → ℝ}
    (h : IsContTimeScalingTriplet t w p) (c : ℝ) :
    let s : ℕ → ℝ := fun n ↦ t n + c * w n
    let u : ℕ → ℝ := fun n ↦ Real.sqrt (w n * Real.sqrt (t n))
    (∀ n, 0 < u n) ∧ (∀ᶠ n in atTop, 0 ≤ s n) ∧
      Tendsto (fun n ↦ s n / (u n) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (u n + 1) / w n) atTop (𝓝 0) := by
  intro s u
  have hw_top := h.tendsto_window_atTop
  obtain ⟨ht, hw, hsw, hwt, -⟩ := h
  have hu_pos (n : ℕ) : 0 < u n :=
    Real.sqrt_pos.mpr (mul_pos (hw n) (Real.sqrt_pos.mpr (ht n)))
  have hst_lim : Tendsto (fun n ↦ s n / t n) atTop (𝓝 1) := by
    have hm : Tendsto (fun n ↦ 1 + c * (w n / t n)) atTop (𝓝 (1 + c * 0)) :=
      tendsto_const_nhds.add (hwt.const_mul c)
    rw [mul_zero, add_zero] at hm
    exact hm.congr fun n ↦ by dsimp only [s]; have := (ht n).ne'; field_simp
  have hs_bounds : ∀ᶠ n in atTop, 0 ≤ s n ∧ s n ≤ 2 * t n := by
    filter_upwards [hst_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hst_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hlo hhi
    exact ⟨((lt_div_iff₀ (ht n)).mp hlo).le.trans' (by simp),
      ((div_lt_iff₀ (ht n)).mp hhi).le⟩
  have hsu_lim : Tendsto (fun n ↦ s n / (u n) ^ 2) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n ↦ 2 * (Real.sqrt (t n) / w n)) atTop (𝓝 0) := by
      simpa using hsw.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (hs_bounds.mono fun _ hn ↦ div_nonneg hn.1 (sq_nonneg _)) ?_
    filter_upwards [hs_bounds] with n hn
    rw [show (u n) ^ 2 = w n * Real.sqrt (t n) from
      Real.sq_sqrt (mul_nonneg (hw n).le (Real.sqrt_nonneg _))]
    refine (div_le_div_of_nonneg_right hn.2 (mul_nonneg (hw n).le (Real.sqrt_nonneg _))).trans_eq ?_
    have hsq := Real.mul_self_sqrt (ht n).le
    have hs_ne := (Real.sqrt_pos.mpr (ht n)).ne'
    have hw_ne := (hw n).ne'
    rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero hw_ne hs_ne) hw_ne]
    linear_combination -2 * w n * hsq
  have huw_lim : Tendsto (fun n ↦ (u n + 1) / w n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ u n / w n) atTop (𝓝 0) := by
      have hsq_lim : Tendsto (fun n ↦ Real.sqrt (Real.sqrt (t n) / w n)) atTop (𝓝 0) := by
        have hc := (Real.continuous_sqrt.tendsto 0).comp hsw
        rw [Real.sqrt_zero] at hc
        exact hc.congr fun _ ↦ rfl
      refine hsq_lim.congr fun n ↦ ?_
      dsimp only [u]
      rw [Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_mul (hw n).le]
      have hw_sq := Real.mul_self_sqrt (hw n).le
      exact (div_eq_div_iff (Real.sqrt_pos.mpr (hw n)).ne' (hw n).ne').mpr
        (by linear_combination -Real.sqrt (Real.sqrt (t n)) * hw_sq)
    have h2 : Tendsto (fun n ↦ 1 / w n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hw_top
    have hadd : Tendsto (fun n ↦ u n / w n + 1 / w n) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    exact hadd.congr fun n ↦ (add_div _ _ _).symm
  exact ⟨hu_pos, hs_bounds.mono fun _ hn ↦ hn.1, hsu_lim, huw_lim⟩

/-- **Continuous-time cutoff profile realization**: for every continuous-time scaling triplet
$(t_n, w_n, p)$, there exists a sequence of finite ergodic continuous-time Markov chain generators
$(S_n, Q_n, \pi_n)$ whose worst-case total-variation discrepancy profiles admit cutoff profile
$(t_n, w_n, p)$. -/
theorem exists_ergodicCTMC_hasCTMCCutoffProfile {t w : ℕ → ℝ} {p : ℝ → ℝ}
    (h : IsContTimeScalingTriplet t w p) :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (Q : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsErgodicGenerator (Q n)) ∧ (∀ n, IsProbDist (π n)) ∧ (∀ n, π n ᵥ* Q n = 0) ∧
        HasCTMCCutoffProfile (fun n ↦ (Q n).ctmcMaxTvDist (π n)) t w p := by
  classical
  have ht_top := h.tendsto_time_atTop
  obtain ⟨ht, hw, hsw, hwt, hp⟩ := h
  let t' : ℕ → ℕ := fun n ↦ max 2 ⌊t n⌋₊
  have ht'2 (n : ℕ) : 2 ≤ t' n := le_max_left 2 ⌊t n⌋₊
  have ht'_pos (n : ℕ) : (0 : ℝ) < (t' n : ℝ) :=
    by exact_mod_cast (Nat.zero_lt_two.trans_le (ht'2 n))
  have hwt' : Tendsto (fun n ↦ w n / (t' n : ℝ)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n ↦ 2 * (w n / t n)) atTop (𝓝 0) := by simpa using hwt.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun n ↦ div_nonneg (hw n).le (ht'_pos n).le) ?_
    filter_upwards [ht_top.eventually (eventually_ge_atTop (2 : ℝ))] with n hn
    have hfl : t n / 2 ≤ (t' n : ℝ) := by
      have h1 : t n - 1 < (⌊t n⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (t n)]
      have h2 : (⌊t n⌋₊ : ℝ) ≤ (t' n : ℝ) := Nat.cast_le.mpr (le_max_right 2 _)
      linarith
    exact (div_le_div_of_nonneg_left (hw n).le (by linarith) hfl).trans_eq (by ring)
  let v : ℕ → ℝ := fun n ↦ w n * ((t' n : ℝ) / w n) ^ (1 / 8 : ℝ)
  let η : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hη_pos (n : ℕ) : 0 < η n := pow_pos (by norm_num) n
  obtain ⟨hv_pos, hev_vt, herr_lim⟩ :=
    intermediate_window_tendsto ht'_pos hw hwt' hp.isCutoffProfile
  have hex (n : ℕ) :
      ∃ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ),
        IsWeakFITParams k ℓ ρ ∧ ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8)) ∧
          (v n ≤ (t' n : ℝ) / 5 →
            (16 * (ℓ 0 : ℝ) + 8) * ε ≤ η n / 2 ∧
              natProfileSupDist (fun m : ℕ ↦ fitTargetProfile k ℓ ρ (m : ℝ))
                (fun m : ℕ ↦ p (((m : ℝ) - (t' n : ℝ)) / w n)) ≤
                  η n / 2 + (1 - p (-v n / w n) + p (v n / w n)) ∧
              natProfileSupDist (fitMaxTvDist k ℓ ρ ε)
                (fun m : ℕ ↦ p (((m : ℝ) - (t' n : ℝ)) / w n)) ≤
                  η n + (1 - p (-v n / w n) + p (v n / w n))) := by
    by_cases hvn : v n ≤ (t' n : ℝ) / 5
    · obtain ⟨k, ℓ, ρ, ε, hW, hε8, hlin, hF, hsc⟩ :=
        exists_isWeakFITParams_approx_scaledProfile (ht'2 n) (hw n) (hv_pos n) hvn
          hp.isCutoffProfile (hη_pos n)
      rw [scaledNatProfileSupDist_eq_natProfileSupDist _ (t' n) (hw n) p] at hsc
      exact ⟨k, ℓ, ρ, ε, hW, hε8, fun _ ↦ ⟨hlin, hF, hsc⟩⟩
    · exact ⟨2, ![3, 2, 3], ![1 / 2, 1 / 2], 1 / 100,
        isFITParams_canonicalWitness.isWeakFITParams, ⟨by norm_num, by norm_num⟩,
        fun hv_abs ↦ absurd hv_abs hvn⟩
  choose k ℓ ρ ε hW hε8 hfit using hex
  have hε2 (n : ℕ) : ε n ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨(hε8 n).1, (hε8 n).2.trans_le ((one_div_le_one_div (by positivity) (by norm_num)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) (ℓ n 0)]))⟩
  let Q : ∀ n, Matrix (FITState (k n) (ℓ n)) (FITState (k n) (ℓ n)) ℝ :=
    fun n ↦ fitMatrix (k n) (ℓ n) (ρ n) (ε n) - 1
  let π : ∀ n, FITState (k n) (ℓ n) → ℝ := fun n ↦ fitStationary (k n) (ℓ n) (ρ n) (ε n)
  refine ⟨fun n ↦ FITState (k n) (ℓ n), fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, Q, π,
    fun n ↦ isErgodicGenerator_sub_one (isStochasticMatrix_fitMatrix (hW n) (hε2 n))
      (isIrreducible_fitMatrix (hW n) (hε2 n)),
    fun n ↦ isProbDist_fitStationary (k n) (ℓ n) (ρ n) (ε n),
    fun n ↦ vecMul_sub_one_eq_zero_iff.mpr (isStationaryMeasure_fitStationary (hW n) (hε2 n)),
    ⟨⟨ht, hw, hsw, hwt, hp⟩, fun c ↦ ?_⟩⟩
  let s : ℕ → ℝ := fun n ↦ t n + c * w n
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (w n * Real.sqrt (t n))
  obtain ⟨hu_pos, hev_s0, hsu_lim, huw_lim⟩ :=
    poisson_scaling_asymptotics ⟨ht, hw, hsw, hwt, hp⟩ c
  rw [Metric.tendsto_nhds]
  intro ξ hξ
  obtain ⟨r, hr_pos, hpr⟩ :=
    Metric.continuousAt_iff.mp (hp.continuous.continuousAt (x := c)) (ξ / 4) (by positivity)
  let err : ℕ → ℝ := fun n ↦ η n + (1 - p (-v n / w n) + p (v n / w n))
  filter_upwards [hev_vt, hev_s0, ht_top.eventually (eventually_ge_atTop (2 : ℝ)),
    huw_lim.eventually (gt_mem_nhds hr_pos),
    herr_lim.eventually (gt_mem_nhds (by positivity : 0 < ξ / 4)),
    hsu_lim.eventually (gt_mem_nhds (by positivity : 0 < ξ / 4))]
    with n hvn hs0 ht2 huw_lt herr_lt hsu_lt
  obtain ⟨hlin, hF_sup, hd_sup⟩ := hfit n hvn
  have ht'_eq : t' n = ⌊t n⌋₊ := max_eq_right (Nat.le_floor (by push_cast; exact ht2))
  have ht'_diff : |t n - (t' n : ℝ)| ≤ 1 := by
    rw [ht'_eq]
    exact abs_sub_le_iff.mpr ⟨by linarith [Nat.lt_floor_add_one (t n)],
      by linarith [Nat.floor_le (ht n).le]⟩
  have hcont_win {m : ℕ} (hm : |(m : ℝ) - s n| < u n) :
      |p (((m : ℝ) - (t' n : ℝ)) / w n) - p c| ≤ ξ / 4 := by
    refine (Real.dist_eq _ _ ▸ hpr ?_).le
    rw [Real.dist_eq, show ((m : ℝ) - (t' n : ℝ)) / w n - c =
        (((m : ℝ) - s n) + (t n - (t' n : ℝ))) / w n by
      dsimp only [s]; have := (hw n).ne'; field_simp; ring, abs_div, abs_of_pos (hw n)]
    exact ((div_le_div_iff_of_pos_right (hw n)).mpr
      ((abs_add_le _ _).trans (add_le_add hm.le ht'_diff))).trans_lt huw_lt
  have htail_nn : 0 ≤ 1 - p (-v n / w n) + p (v n / w n) := by
    linarith [(hp.mem_Icc (-v n / w n)).2, (hp.mem_Icc (v n / w n)).1]
  have hbd := abs_ctmcMaxTvDist_fitMatrix_sub_le (hW n) (hε8 n) hlin hs0 (hu_pos n)
    (hp.mem_Icc c) (fun m ↦ hp.mem_Icc _) (by positivity) (hη_pos n).le
    (by linarith [hη_pos n])
    (hF_sup.trans_eq (by ring)) hd_sup hcont_win
  rw [Real.dist_eq]
  exact hbd.trans_lt (by linarith)

/-- Intended-domain witness: the smooth logistic scaling triplet
$(n + 1, (n + 1)^{3/4}, (1 + e^c)^{-1})$ is realized by a sequence of finite ergodic continuous-time
Markov chain generators. -/
theorem exists_ergodicCTMC_logisticCutoffProfile :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (Q : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsErgodicGenerator (Q n)) ∧ (∀ n, IsProbDist (π n)) ∧ (∀ n, π n ᵥ* Q n = 0) ∧
        HasCTMCCutoffProfile (fun n ↦ (Q n).ctmcMaxTvDist (π n)) (fun n : ℕ ↦ (n : ℝ) + 1)
          (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (3 / 4 : ℝ)) logisticCutoffProfile :=
  exists_ergodicCTMC_hasCTMCCutoffProfile isContTimeScalingTriplet_logisticCutoffProfile

end ContinuousRealization

end Papers.arxiv_2509_23069
