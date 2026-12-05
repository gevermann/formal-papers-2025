module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svante Janson, "A note on Pólya urns: the
   winner may lead all the time", arXiv:2506.14859v1, https://arxiv.org/abs/2506.14859v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Unfair Pólya urn definitions and Markov-chain reduction

This file defines the transition probability mass functions, Markov kernels, and path laws of
finite-colour unfair Pólya urns and their two-colour `(B, W)` specialization, together with the
majority/plurality predicates and the finite-prefix Markov reduction showing that positive
probability of eventual dominance implies positive probability of leading at all times.

## Main declarations

* `Papers.«arxiv-2506.14859».polyaAdd`, `Papers.«arxiv-2506.14859».polyaUrnStepPMF`,
  `Papers.«arxiv-2506.14859».polyaUrnKernel`, `Papers.«arxiv-2506.14859».polyaUrnLaw` — transition
  mechanism and Markov-chain path law for an unfair `ι`-colour Pólya urn.
* `Papers.«arxiv-2506.14859».twoColorPolyaStepPMF`,
  `Papers.«arxiv-2506.14859».twoColorPolyaKernel`,
  `Papers.«arxiv-2506.14859».twoColorPolyaLaw`,
  `Papers.«arxiv-2506.14859».polyaUrnLaw_map_pair_eq_twoColorPolyaLaw` — direct `ℕ × ℕ` two-colour
  Pólya urn path law and its equivalence with the `Bool`-indexed urn.
* `Papers.«arxiv-2506.14859».IsMajority`, `Papers.«arxiv-2506.14859».IsPlurality` — majority and
  plurality predicates for a distinguished colour.
* `Papers.«arxiv-2506.14859».polyaUrnLaw_pos_forall_of_pos_eventually` — Markov prefix
  reordering reduction from eventual dominance to dominance at all times.

## Source correspondence

* Introduction and main theorem setup in `sjN17.tex`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2506_14859

/-! ### Finite-colour unfair Pólya urns -/

/-- Updates the urn composition `x : ι → ℕ` after drawing a ball of colour `i` and replacing it
with `m i` additional balls of colour `i`. -/
noncomputable def polyaAdd {ι : Type*} (m : ι → ℕ) (x : ι → ℕ) (i : ι) : ι → ℕ :=
  let _ := Classical.decEq ι
  fun j ↦ if j = i then x j + m i else x j

theorem polyaAdd_def {ι : Type*} (m : ι → ℕ) (x : ι → ℕ) (i : ι) :
    polyaAdd m x i = let _ := Classical.decEq ι; fun j ↦ if j = i then x j + m i else x j := rfl

@[simp]
theorem polyaAdd_self {ι : Type*} (m : ι → ℕ) (x : ι → ℕ) (i : ι) :
    polyaAdd m x i i = x i + m i := by
  classical
  simp [polyaAdd_def]

@[simp]
theorem polyaAdd_of_ne {ι : Type*} (m : ι → ℕ) (x : ι → ℕ) {i j : ι} (h : j ≠ i) :
    polyaAdd m x i j = x j := by
  classical
  simp [polyaAdd_def, h]

/-- Each draw never decreases the number of balls of any colour. -/
theorem le_polyaAdd {ι : Type*} (m : ι → ℕ) (x : ι → ℕ) (i j : ι) :
    x j ≤ polyaAdd m x i j := by
  classical
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Total ball count after drawing colour `i`. -/
theorem sum_polyaAdd {ι : Type*} [Fintype ι] (m : ι → ℕ) (x : ι → ℕ) (i : ι) :
    ∑ j, polyaAdd m x i j = ∑ j, x j + m i := by
  classical
  have hterm (j : ι) : polyaAdd m x i j = x j + if j = i then m i else 0 := by
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- When every replacement weight `m k` is positive, distinct drawn colours yield distinct next
states. -/
theorem eq_of_polyaAdd_eq {ι : Type*} {m : ι → ℕ} (hm : ∀ k, 0 < m k) {x : ι → ℕ} {i j : ι}
    (h : polyaAdd m x i = polyaAdd m x j) : i = j := by
  by_contra hij
  have hi := congrFun h i
  rw [polyaAdd_self, polyaAdd_of_ne _ _ hij] at hi
  have hmi := hm i
  omega

/-- Colour-draw distribution on `ι` proportional to the ball counts `x`, assuming the urn is
nonempty. -/
noncomputable def polyaDrawPMF {ι : Type*} [Fintype ι] (x : ι → ℕ)
    (hx : ∑ j, x j ≠ 0) : PMF ι :=
  PMF.ofFintype (fun i ↦ (x i : ℝ≥0∞) / ((∑ j, x j : ℕ) : ℝ≥0∞)) <| by
    have hsum_ne : ((∑ j, x j : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hx
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    norm_cast
    exact ENNReal.div_self hsum_ne (ENNReal.natCast_ne_top _)

theorem polyaDrawPMF_apply {ι : Type*} [Fintype ι] (x : ι → ℕ)
    (hx : ∑ j, x j ≠ 0) (i : ι) :
    polyaDrawPMF x hx i = (x i : ℝ≥0∞) / ((∑ j, x j : ℕ) : ℝ≥0∞) := rfl

/-- One-step transition probability mass function on `ι → ℕ` for an unfair Pólya urn with
replacement weights `m`; totalized to a point mass at `x` if the urn is empty. -/
noncomputable def polyaUrnStepPMF {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (x : ι → ℕ) : PMF (ι → ℕ) :=
  if hx : ∑ j, x j = 0 then PMF.pure x else (polyaDrawPMF x hx).map (polyaAdd m x)

theorem polyaUrnStepPMF_def {ι : Type*} [Fintype ι] (m : ι → ℕ) (x : ι → ℕ) :
    polyaUrnStepPMF m x =
      if hx : ∑ j, x j = 0 then PMF.pure x else (polyaDrawPMF x hx).map (polyaAdd m x) := rfl

@[simp]
theorem polyaUrnStepPMF_of_sum_eq_zero {ι : Type*} [Fintype ι] (m : ι → ℕ)
    {x : ι → ℕ} (hx : ∑ j, x j = 0) : polyaUrnStepPMF m x = PMF.pure x := by
  simp [polyaUrnStepPMF_def, hx]

/-- Unfolded form of `polyaUrnStepPMF` for a nonempty urn. -/
theorem polyaUrnStepPMF_of_sum_ne_zero {ι : Type*} [Fintype ι] (m : ι → ℕ)
    {x : ι → ℕ} (hx : ∑ j, x j ≠ 0) :
    polyaUrnStepPMF m x = (polyaDrawPMF x hx).map (polyaAdd m x) := by
  simp [polyaUrnStepPMF_def, hx]

/-- Transition mass of `polyaUrnStepPMF` to `polyaAdd m x i` when all replacement weights are
positive and the urn is nonempty. -/
theorem polyaUrnStepPMF_polyaAdd {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ k, 0 < m k) {x : ι → ℕ} (hx : ∑ j, x j ≠ 0) (i : ι) :
    polyaUrnStepPMF m x (polyaAdd m x i) =
      (x i : ℝ≥0∞) / ((∑ j, x j : ℕ) : ℝ≥0∞) := by
  classical
  rw [polyaUrnStepPMF_of_sum_ne_zero m hx, PMF.map_apply]
  refine (tsum_congr (g := fun a : ι ↦ if a = i then polyaDrawPMF x hx i else 0)
    fun a ↦ ?_).trans ?_
  · by_cases hai : a = i
    · subst hai; simp
    · have hne : polyaAdd m x i ≠ polyaAdd m x a := fun heq ↦ hai (eq_of_polyaAdd_eq hm heq).symm
      simp [hne, hai]
  · rw [tsum_ite_eq, polyaDrawPMF_apply]

/-- Every state receiving positive one-step mass from a nonempty urn `x` arises by adding `m i`
balls to a colour `i` with `0 < x i`. -/
theorem exists_polyaAdd_of_polyaUrnStepPMF_ne_zero {ι : Type*} [Fintype ι]
    {m : ι → ℕ} {x y : ι → ℕ} (hx : ∑ j, x j ≠ 0) (hy : polyaUrnStepPMF m x y ≠ 0) :
    ∃ i : ι, 0 < x i ∧ y = polyaAdd m x i := by
  rw [polyaUrnStepPMF_of_sum_ne_zero m hx, PMF.map_apply] at hy
  by_contra! hno
  apply hy
  refine tsum_eq_zero_iff.2 fun i ↦ ?_
  split_ifs with heq
  · rcases Nat.eq_zero_or_pos (x i) with hxi | hxi
    · simp [polyaDrawPMF_apply, hxi]
    · exact False.elim (hno i hxi heq)
  · rfl

/-- Markov transition kernel of the unfair Pólya urn on `ι → ℕ`. -/
noncomputable def polyaUrnKernel {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    Kernel (ι → ℕ) (ι → ℕ) :=
  Kernel.ofPMF (polyaUrnStepPMF m)

theorem polyaUrnKernel_def {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    polyaUrnKernel m = Kernel.ofPMF (polyaUrnStepPMF m) := rfl

/-- `polyaUrnKernel` is a Markov kernel. -/
instance instIsMarkovKernel_polyaUrnKernel {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    IsMarkovKernel (polyaUrnKernel m) := by
  rw [polyaUrnKernel_def]
  infer_instance

@[simp]
theorem polyaUrnKernel_apply_singleton {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (x y : ι → ℕ) :
    polyaUrnKernel m x {y} = polyaUrnStepPMF m x y := by
  rw [polyaUrnKernel_def, Kernel.ofPMF_apply_singleton]

/-- Path law of the unfair Pólya urn with replacement weights `m` started at `x₀`. -/
noncomputable def polyaUrnLaw {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (x₀ : ι → ℕ) : Measure (ℕ → ι → ℕ) :=
  markovChainLaw (Measure.dirac x₀) (polyaUrnKernel m)

theorem polyaUrnLaw_def {ι : Type*} [Fintype ι] (m : ι → ℕ) (x₀ : ι → ℕ) :
    polyaUrnLaw m x₀ = markovChainLaw (Measure.dirac x₀) (polyaUrnKernel m) := rfl

/-- `polyaUrnLaw` is a probability measure. -/
instance instIsProbabilityMeasure_polyaUrnLaw {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (x₀ : ι → ℕ) : IsProbabilityMeasure (polyaUrnLaw m x₀) := by
  rw [polyaUrnLaw_def]
  infer_instance

@[simp]
theorem polyaUrnLaw_map_eval_zero {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (x₀ : ι → ℕ) : (polyaUrnLaw m x₀).map (fun x ↦ x 0) = Measure.dirac x₀ := by
  rw [polyaUrnLaw_def, markovChainLaw_map_eval_zero]

/-- Almost surely under `polyaUrnLaw m x₀`, the initial urn state at time `0` is `x₀`. -/
theorem polyaUrnLaw_ae_eval_zero {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (x₀ : ι → ℕ) : ∀ᵐ x ∂(polyaUrnLaw m x₀), x 0 = x₀ := by
  rw [polyaUrnLaw_def]
  exact markovChainLaw_dirac_ae_apply_zero (polyaUrnKernel m) x₀

/-- Finite-prefix cylinder probability under `polyaUrnLaw` as a product of `polyaUrnStepPMF`. -/
theorem polyaUrnLaw_map_prefix_apply_singleton {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (x₀ : ι → ℕ) (n : ℕ) (w : Fin (n + 1) → ι → ℕ) :
    ((polyaUrnLaw m x₀).map fun x (i : Fin (n + 1)) ↦ x i.1) {w} =
      (Measure.dirac x₀) {w 0} * ∏ i : Fin n, polyaUrnStepPMF m (w i.castSucc) (w i.succ) := by
  rw [polyaUrnLaw_def, markovChainLaw_map_prefix_apply_singleton]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ polyaUrnKernel_apply_singleton m _ _

/-- Almost surely under `polyaUrnLaw m x₀`, every step either preserves an empty urn or adds
`m i` to some colour `i` with `0 < x n i`. -/
theorem polyaUrnLaw_ae_step {ι : Type*} [Fintype ι] (m : ι → ℕ) (x₀ : ι → ℕ) :
    ∀ᵐ x ∂(polyaUrnLaw m x₀), ∀ n : ℕ,
      (∑ j, x n j = 0 ∧ x (n + 1) = x n) ∨
        ∃ i : ι, 0 < x n i ∧ x (n + 1) = polyaAdd m (x n) i := by
  rw [ae_all_iff]
  intro n
  let bad : Set ((ι → ℕ) × (ι → ℕ)) :=
    {p | ¬ ((∑ j, p.1 j = 0 ∧ p.2 = p.1) ∨
      ∃ i : ι, 0 < p.1 i ∧ p.2 = polyaAdd m p.1 i)}
  have hbad_meas : MeasurableSet bad :=
    Set.to_countable bad |>.measurableSet
  have hnull : (polyaUrnLaw m x₀).map (fun x ↦ (x n, x (n + 1))) bad = 0 := by
    rw [polyaUrnLaw_def, markovChainLaw_map_pair_succ, Measure.compProd_apply hbad_meas]
    refine lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad_meas) |>.2 ?_
    have hpt : ∀ u : ι → ℕ, (polyaUrnKernel m u) (Prod.mk u ⁻¹' bad) = 0 := fun u ↦ by
      rw [measure_eq_zero_iff_ae_notMem]
      have hcount : ∀ᵐ v ∂(polyaUrnKernel m u), polyaUrnKernel m u {v} ≠ 0 := by
        rw [ae_iff]
        have hunion : {v | ¬ polyaUrnKernel m u {v} ≠ 0} =
            ⋃ v ∈ {v : ι → ℕ | polyaUrnKernel m u {v} = 0}, ({v} : Set (ι → ℕ)) := by
          ext v; simp
        rw [hunion, measure_biUnion_null_iff (Set.to_countable _)]
        intro v hv
        exact hv
      filter_upwards [hcount] with v hv
      simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq, not_not]
      rw [polyaUrnKernel_apply_singleton] at hv
      by_cases hu : ∑ j, u j = 0
      · left
        refine ⟨hu, ?_⟩
        rw [polyaUrnStepPMF_of_sum_eq_zero m hu, PMF.pure_apply] at hv
        by_contra hne
        simp [hne] at hv
      · right
        exact exists_polyaAdd_of_polyaUrnStepPMF_ne_zero hu hv
    exact ae_of_all _ hpt
  have hpre : (fun x : ℕ → ι → ℕ ↦ (x n, x (n + 1))) ⁻¹' bad =
      {x : ℕ → ι → ℕ | ¬ ((∑ j, x n j = 0 ∧ x (n + 1) = x n) ∨
        ∃ i : ι, 0 < x n i ∧ x (n + 1) = polyaAdd m (x n) i)} := rfl
  rw [Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
    hbad_meas, hpre] at hnull
  exact ae_iff.2 hnull

/-- Colours initially absent (`x₀ j = 0`) remain absent at all times almost surely. -/
theorem polyaUrnLaw_ae_eq_zero_of_init_zero {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (x₀ : ι → ℕ) {j : ι} (hj : x₀ j = 0) :
    ∀ᵐ x ∂(polyaUrnLaw m x₀), ∀ n : ℕ, x n j = 0 := by
  filter_upwards [polyaUrnLaw_ae_eval_zero m x₀, polyaUrnLaw_ae_step m x₀] with x hx0 hstep n
  induction n with
  | zero => simp [hx0, hj]
  | succ n ih =>
    rcases hstep n with ⟨_, heq⟩ | ⟨i, hpos, heq⟩
    · simp [heq, ih]
    · have hij : j ≠ i := fun he ↦ by subst he; omega
      simp [heq, hij, ih]

/-- Ball counts are nondecreasing along sample paths almost surely. -/
theorem polyaUrnLaw_ae_monotone {ι : Type*} [Fintype ι] (m : ι → ℕ) (x₀ : ι → ℕ) :
    ∀ᵐ x ∂(polyaUrnLaw m x₀), ∀ n j, x₀ j ≤ x n j ∧ x n j ≤ x (n + 1) j := by
  filter_upwards [polyaUrnLaw_ae_eval_zero m x₀, polyaUrnLaw_ae_step m x₀] with x hx0 hstep
  have hstep_le : ∀ n j, x n j ≤ x (n + 1) j := fun n j ↦ by
    rcases hstep n with ⟨_, heq⟩ | ⟨i, _, heq⟩
    · simp [heq]
    · simp [heq, le_polyaAdd]
  have h0_le : ∀ n j, x₀ j ≤ x n j := fun n j ↦ by
    induction n with
    | zero => simp [hx0]
    | succ n ih => exact ih.trans (hstep_le n j)
  exact fun n j ↦ ⟨h0_le n j, hstep_le n j⟩

/-! ### Two-colour `(B, W)` specialization -/

/-- One-step transition probability mass function on `ℕ × ℕ` for a two-colour Pólya urn `(B, W)`
with replacement weights `mb` (black) and `mw` (white). -/
noncomputable def twoColorPolyaStepPMF (mb mw : ℕ) (bw : ℕ × ℕ) : PMF (ℕ × ℕ) :=
  (polyaUrnStepPMF (fun c ↦ cond c mb mw) (fun c ↦ cond c bw.1 bw.2)).map
    (fun y ↦ (y true, y false))

theorem twoColorPolyaStepPMF_def (mb mw : ℕ) (bw : ℕ × ℕ) :
    twoColorPolyaStepPMF mb mw bw =
      (polyaUrnStepPMF (fun c ↦ cond c mb mw) (fun c ↦ cond c bw.1 bw.2)).map
        (fun y ↦ (y true, y false)) := rfl

/-- Markov transition kernel on `ℕ × ℕ` for the two-colour Pólya urn. -/
noncomputable def twoColorPolyaKernel (mb mw : ℕ) : Kernel (ℕ × ℕ) (ℕ × ℕ) :=
  Kernel.ofPMF (twoColorPolyaStepPMF mb mw)

theorem twoColorPolyaKernel_def (mb mw : ℕ) :
    twoColorPolyaKernel mb mw = Kernel.ofPMF (twoColorPolyaStepPMF mb mw) := rfl

/-- `twoColorPolyaKernel` is a Markov kernel. -/
instance instIsMarkovKernel_twoColorPolyaKernel (mb mw : ℕ) :
    IsMarkovKernel (twoColorPolyaKernel mb mw) := by
  rw [twoColorPolyaKernel_def]
  infer_instance

@[simp]
theorem twoColorPolyaKernel_apply_singleton (mb mw : ℕ) (bw uv : ℕ × ℕ) :
    twoColorPolyaKernel mb mw bw {uv} = twoColorPolyaStepPMF mb mw bw uv := by
  rw [twoColorPolyaKernel_def, Kernel.ofPMF_apply_singleton]

/-- Path law on `ℕ → ℕ × ℕ` of the two-colour Pólya urn `(B_n, W_n)` started at `(b₀, w₀)`. -/
noncomputable def twoColorPolyaLaw (mb mw b₀ w₀ : ℕ) : Measure (ℕ → ℕ × ℕ) :=
  markovChainLaw (Measure.dirac (b₀, w₀)) (twoColorPolyaKernel mb mw)

theorem twoColorPolyaLaw_def (mb mw b₀ w₀ : ℕ) :
    twoColorPolyaLaw mb mw b₀ w₀ =
      markovChainLaw (Measure.dirac (b₀, w₀)) (twoColorPolyaKernel mb mw) := rfl

/-- `twoColorPolyaLaw` is a probability measure. -/
instance instIsProbabilityMeasure_twoColorPolyaLaw (mb mw b₀ w₀ : ℕ) :
    IsProbabilityMeasure (twoColorPolyaLaw mb mw b₀ w₀) := by
  rw [twoColorPolyaLaw_def]
  infer_instance

/-- Transition mass of `twoColorPolyaStepPMF` for drawing black (`(b + mb, w)`). -/
theorem twoColorPolyaStepPMF_black {mb mw b w : ℕ} (hmb : 0 < mb)
    (hb : b + w ≠ 0) :
    twoColorPolyaStepPMF mb mw (b, w) (b + mb, w) =
      (b : ℝ≥0∞) / ((b + w : ℕ) : ℝ≥0∞) := by
  let m : Bool → ℕ := fun c ↦ cond c mb mw
  let x : Bool → ℕ := fun c ↦ cond c b w
  have hx : ∑ c, x c ≠ 0 := by simpa [x] using hb
  have hsum_eq : ∑ c, x c = b + w := by simp [x]
  have hpair : (fun y : Bool → ℕ ↦ (y true, y false)) ∘ polyaAdd m x =
      fun c ↦ cond c (b + mb, w) (b, w + mw) := by
    funext c
    cases c <;> simp [m, x]
  rw [twoColorPolyaStepPMF_def, polyaUrnStepPMF_of_sum_ne_zero m hx, PMF.map_comp, hpair,
    PMF.map_apply]
  refine (tsum_congr (g := fun c : Bool ↦ if c = true then polyaDrawPMF x hx true else 0)
    fun c ↦ ?_).trans ?_
  · cases c
    · have hne : (b + mb, w) ≠ (b, w + mw) := fun h ↦ by
        have h1 : b + mb = b := congrArg Prod.fst h
        omega
      simp [hne]
    · simp
  · rw [tsum_ite_eq, polyaDrawPMF_apply, hsum_eq]
    rfl

/-- Transition mass of `twoColorPolyaStepPMF` for drawing white (`(b, w + mw)`). -/
theorem twoColorPolyaStepPMF_white {mb mw b w : ℕ} (hmw : 0 < mw)
    (hb : b + w ≠ 0) :
    twoColorPolyaStepPMF mb mw (b, w) (b, w + mw) =
      (w : ℝ≥0∞) / ((b + w : ℕ) : ℝ≥0∞) := by
  let m : Bool → ℕ := fun c ↦ cond c mb mw
  let x : Bool → ℕ := fun c ↦ cond c b w
  have hx : ∑ c, x c ≠ 0 := by simpa [x] using hb
  have hsum_eq : ∑ c, x c = b + w := by simp [x]
  have hpair : (fun y : Bool → ℕ ↦ (y true, y false)) ∘ polyaAdd m x =
      fun c ↦ cond c (b + mb, w) (b, w + mw) := by
    funext c
    cases c <;> simp [m, x]
  rw [twoColorPolyaStepPMF_def, polyaUrnStepPMF_of_sum_ne_zero m hx, PMF.map_comp, hpair,
    PMF.map_apply]
  refine (tsum_congr (g := fun c : Bool ↦ if c = false then polyaDrawPMF x hx false else 0)
    fun c ↦ ?_).trans ?_
  · cases c
    · simp
    · have hne : (b, w + mw) ≠ (b + mb, w) := fun h ↦ by
        have h1 : w + mw = w := congrArg Prod.snd h
        omega
      simp [hne]
  · rw [tsum_ite_eq, polyaDrawPMF_apply, hsum_eq]
    rfl

/-- Identifying the two-colour `(B, W)` urn with the `Bool`-indexed urn via `(x true, x false)`. -/
theorem polyaUrnLaw_map_pair_eq_twoColorPolyaLaw (mb mw b₀ w₀ : ℕ) :
    (polyaUrnLaw (fun c ↦ cond c mb mw) (fun c ↦ cond c b₀ w₀)).map
        (fun x n ↦ (x n true, x n false)) =
      twoColorPolyaLaw mb mw b₀ w₀ := by
  let f : (Bool → ℕ) → ℕ × ℕ := fun y ↦ (y true, y false)
  have hf : Measurable f := measurable_of_countable f
  rw [polyaUrnLaw_def, twoColorPolyaLaw_def]
  have hmap := Measure.markovChainLaw_map_comp (Measure.dirac (fun c ↦ cond c b₀ w₀))
    (polyaUrnKernel (fun c ↦ cond c mb mw)) (twoColorPolyaKernel mb mw) hf fun s ↦ by
      rw [polyaUrnKernel_def, Kernel.ofPMF_apply, PMF.toMeasure_map _ _ hf,
        twoColorPolyaKernel_def, Kernel.ofPMF_apply]
      congr 1
      ext p
      have hs : s = fun c ↦ cond c (s true) (s false) := by
        funext c; cases c <;> rfl
      conv_lhs => rw [hs]
      rfl
  rwa [Measure.map_dirac' hf] at hmap

/-! ### Majority, plurality, and Markov prefix reduction -/

/-- Colour `i₀` holds a strict majority in composition `x` if `x i₀ > ∑ j ≠ i₀, x j`. -/
def IsMajority {ι : Type*} [Fintype ι] (x : ι → ℕ) (i₀ : ι) : Prop :=
  let _ := Classical.decEq ι
  ∑ j ∈ Finset.univ.erase i₀, x j < x i₀

theorem isMajority_def {ι : Type*} [Fintype ι] (x : ι → ℕ) (i₀ : ι) :
    IsMajority x i₀ ↔ let _ := Classical.decEq ι; ∑ j ∈ Finset.univ.erase i₀, x j < x i₀ :=
  Iff.rfl

@[simp]
theorem isMajority_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℕ) (i₀ : ι) :
    IsMajority x i₀ ↔ ∑ j ∈ Finset.univ.erase i₀, x j < x i₀ := by
  classical
  rw [isMajority_def]
  congr!

/-- Strict majority expressed in terms of the total ball count: `∑ j, x j < 2 * x i₀`. -/
theorem isMajority_iff_sum_lt_two_mul {ι : Type*} [Fintype ι] (x : ι → ℕ) (i₀ : ι) :
    IsMajority x i₀ ↔ ∑ j, x j < 2 * x i₀ := by
  classical
  rw [isMajority_iff, ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)]
  omega

theorem isMajority_bool_true_iff (x : Bool → ℕ) :
    IsMajority x true ↔ x false < x true := by
  rw [isMajority_iff]
  simp

/-- Colour `i₀` holds a strict plurality in composition `x` if `x i₀ > x j` for all `j ≠ i₀`. -/
def IsPlurality {ι : Type*} (x : ι → ℕ) (i₀ : ι) : Prop :=
  ∀ j, j ≠ i₀ → x j < x i₀

@[simp]
theorem isPlurality_iff {ι : Type*} (x : ι → ℕ) (i₀ : ι) :
    IsPlurality x i₀ ↔ ∀ j, j ≠ i₀ → x j < x i₀ := Iff.rfl

/-- Strict majority implies strict plurality. -/
theorem IsMajority.isPlurality {ι : Type*} [Fintype ι] {x : ι → ℕ} {i₀ : ι}
    (h : IsMajority x i₀) : IsPlurality x i₀ := by
  classical
  intro j hj
  rw [isMajority_iff] at h
  exact lt_of_le_of_lt
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)) h

theorem isPlurality_bool_true_iff (x : Bool → ℕ) :
    IsPlurality x true ↔ x false < x true := by
  rw [isPlurality_iff]
  exact ⟨fun h ↦ h false Bool.false_ne_true, fun h j hj ↦ by cases j <;> simp_all⟩

private noncomputable def drawList {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (k : ι → ℕ) : List ι :=
  List.replicate (k i₀) i₀ ++
    (Finset.univ.erase i₀).toList.flatMap (fun j ↦ List.replicate (k j) j)

private lemma sum_map_eq_sum_toFinset_of_nodup {ι : Type*} [DecidableEq ι] (l : List ι)
    (hl : l.Nodup) (k : ι → ℕ) : (l.map k).sum = ∑ j ∈ l.toFinset, k j := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnodup := List.nodup_cons.1 hl
    rw [List.map_cons, List.sum_cons, ih hnodup.2, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnodup.1)]

private lemma drawList_length {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (k : ι → ℕ) :
    (drawList i₀ k).length = ∑ j, k j := by
  rw [drawList, List.length_append, List.length_replicate, List.length_flatMap]
  simp only [List.length_replicate]
  change k i₀ + ((Finset.univ.erase i₀).toList.map k).sum = ∑ j, k j
  rw [sum_map_eq_sum_toFinset_of_nodup _ (Finset.nodup_toList _),
    show (Finset.univ.erase i₀).toList.toFinset = Finset.univ.erase i₀ by ext; simp]
  exact Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)

private lemma sum_map_ite_of_nodup {ι : Type*} [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    (k : ι → ℕ) (j : ι) :
    (l.map fun a ↦ if a = j then k a else 0).sum = if j ∈ l then k j else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnodup := List.nodup_cons.1 hl
    rw [List.map_cons, List.sum_cons, ih hnodup.2]
    by_cases hj : a = j
    · subst hj
      simp [hnodup.1]
    · simp [hj, Ne.symm hj]

private lemma drawList_count {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (k : ι → ℕ) (j : ι) : (drawList i₀ k).count j = k j := by
  rw [drawList, List.count_append, List.count_replicate, List.count_flatMap]
  simp only [Function.comp_def, List.count_replicate, beq_iff_eq]
  rw [sum_map_ite_of_nodup (Finset.univ.erase i₀).toList (Finset.nodup_toList _) k j]
  by_cases hji : i₀ = j
  · subst hji
    simp [Finset.mem_toList]
  · have hmem : j ∈ (Finset.univ.erase i₀).toList := by simp [Ne.symm hji]
    simp [hji, hmem]

private lemma drawList_get_eq_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (k : ι → ℕ) {r : ℕ} (hr : r < k i₀) (hrN : r < (drawList i₀ k).length) :
    (drawList i₀ k)[r]'hrN = i₀ := by
  have hr_rep : r < (List.replicate (k i₀) i₀).length := by simpa using hr
  have hget : (drawList i₀ k)[r]'hrN = (List.replicate (k i₀) i₀)[r]'hr_rep := by
    simp only [drawList]
    exact List.getElem_append_left hr_rep
  rw [hget]
  simp

private noncomputable def walkStatesNat {ι : Type*} (m : ι → ℕ) (x₀ : ι → ℕ) (L : List ι) :
    ℕ → ι → ℕ
  | 0 => x₀
  | r + 1 => if hr : r < L.length then polyaAdd m (walkStatesNat m x₀ L r) (L[r]'hr)
      else walkStatesNat m x₀ L r

private lemma walkStatesNat_zero {ι : Type*} (m : ι → ℕ) (x₀ : ι → ℕ) (L : List ι) :
    walkStatesNat m x₀ L 0 = x₀ := rfl

private lemma walkStatesNat_succ_of_lt {ι : Type*} (m : ι → ℕ) (x₀ : ι → ℕ) (L : List ι)
    {r : ℕ} (hr : r < L.length) :
    walkStatesNat m x₀ L (r + 1) = polyaAdd m (walkStatesNat m x₀ L r) (L[r]'hr) := by
  simp [walkStatesNat, hr]

private lemma walkStatesNat_apply {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (x₀ : ι → ℕ)
    (L : List ι) {r : ℕ} (hr : r ≤ L.length) (j : ι) :
    walkStatesNat m x₀ L r j = x₀ j + (L.take r).count j * m j := by
  induction r with
  | zero => simp [walkStatesNat]
  | succ r ih =>
    have hrL : r < L.length := by omega
    rw [walkStatesNat_succ_of_lt m x₀ L hrL, List.take_succ_eq_append_getElem hrL,
      List.count_append]
    by_cases hj : j = L[r]'hrL
    · subst hj
      rw [polyaAdd_self, ih hrL.le]
      simp [add_mul, add_assoc]
    · rw [polyaAdd_of_ne _ _ hj, ih hrL.le]
      simp [Ne.symm hj]

private lemma exists_counts_of_polyaUrnLaw_eval_pos {ι : Type*} [Fintype ι] {m : ι → ℕ}
    {x₀ xN : ι → ℕ} (hx₀_ne : ∑ j, x₀ j ≠ 0) {N : ℕ}
    (hpos : 0 < (polyaUrnLaw m x₀) {x : ℕ → ι → ℕ | x N = xN}) :
    ∃ k : ι → ℕ, ∑ j, k j = N ∧ (∀ j, x₀ j = 0 → k j = 0) ∧
      xN = fun j ↦ x₀ j + k j * m j := by
  classical
  have hae : ¬ ∀ᵐ x ∂(polyaUrnLaw m x₀), x N ≠ xN := by
    intro hnull
    rw [ae_iff] at hnull
    have : {x : ℕ → ι → ℕ | x N = xN} = {x : ℕ → ι → ℕ | ¬ x N ≠ xN} := by
      ext x; simp
    rw [this, hnull] at hpos
    exact lt_irrefl 0 hpos
  have hex_good : ∃ x : ℕ → ι → ℕ,
      x 0 = x₀ ∧
      (∀ n : ℕ, (∑ j, x n j = 0 ∧ x (n + 1) = x n) ∨
        ∃ i : ι, 0 < x n i ∧ x (n + 1) = polyaAdd m (x n) i) ∧
      (∀ n j, x₀ j ≤ x n j) ∧ x N = xN := by
    have hgood_ae : ∀ᵐ x ∂(polyaUrnLaw m x₀),
        x 0 = x₀ ∧
        (∀ n : ℕ, (∑ j, x n j = 0 ∧ x (n + 1) = x n) ∨
          ∃ i : ι, 0 < x n i ∧ x (n + 1) = polyaAdd m (x n) i) ∧
        (∀ n j, x₀ j ≤ x n j) := by
      filter_upwards [polyaUrnLaw_ae_eval_zero m x₀, polyaUrnLaw_ae_step m x₀,
        polyaUrnLaw_ae_monotone m x₀] with x hx0 hstep hmono
      exact ⟨hx0, hstep, fun n j ↦ (hmono n j).1⟩
    by_contra! hno
    apply hae
    filter_upwards [hgood_ae] with x ⟨hx0, hstep, hmono⟩ hxN
    exact hno x hx0 hstep hmono hxN
  obtain ⟨x, hx0, hstep, hmono, hxN⟩ := hex_good
  have hind : ∀ n : ℕ, ∃ k : ι → ℕ,
      ∑ j, k j = n ∧ (∀ j, x₀ j = 0 → k j = 0) ∧ x n = fun j ↦ x₀ j + k j * m j := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp, fun _ _ ↦ rfl, by simpa using hx0⟩
    | succ n ih =>
      obtain ⟨k, hsum, hzero, hval⟩ := ih
      rcases hstep n with ⟨h0, _⟩ | ⟨i, hpos_i, heq⟩
      · have hle : ∑ j, x₀ j ≤ ∑ j, x n j := Finset.sum_le_sum fun j _ ↦ hmono n j
        omega
      · refine ⟨fun j ↦ k j + if j = i then 1 else 0, ?_, ?_, ?_⟩
        · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsum]
        · intro j hj
          have hij : j ≠ i := fun hji ↦ by
            subst hji
            have h0i : x n j = 0 := by rw [hval]; simp [hj, hzero j hj]
            omega
          simp [hzero j hj, hij]
        · funext j
          rw [heq, polyaAdd_def]
          by_cases hji : j = i
          · subst hji; simp [hval, add_mul, add_assoc]
          · simp [hval, hji]
  obtain ⟨k, hsum, hzero, hval⟩ := hind N
  exact ⟨k, hsum, hzero, hxN ▸ hval⟩

/-- If a path property `P` holds initially at `x₀`, is preserved under increasing only `i₀`
and under decreasing colours while keeping `i₀` fixed, and holds eventually with positive
probability under `polyaUrnLaw m x₀`, then `P` holds at all times `n ≥ 0` with positive
probability. -/
theorem polyaUrnLaw_pos_forall_of_pos_eventually {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ j, 0 < m j) (x₀ : ι → ℕ) (i₀ : ι) {P : (ι → ℕ) → Prop}
    (hphase1 : ∀ y : ι → ℕ, x₀ i₀ ≤ y i₀ → (∀ j, j ≠ i₀ → y j = x₀ j) → P y)
    (hphase2 : ∀ xN y : ι → ℕ, P xN → y i₀ = xN i₀ → (∀ j, y j ≤ xN j) → P y)
    (hevent : 0 < polyaUrnLaw m x₀ {x | ∃ N, ∀ n ≥ N, P (x n)}) :
    0 < polyaUrnLaw m x₀ {x | ∀ n, P (x n)} := by
  classical
  by_cases hx₀_zero : ∑ j, x₀ j = 0
  · have hae_const : ∀ᵐ x ∂(polyaUrnLaw m x₀), ∀ n : ℕ, x n = x₀ := by
      filter_upwards [polyaUrnLaw_ae_eval_zero m x₀, polyaUrnLaw_ae_step m x₀] with
        x hx0 hstep n
      induction n with
      | zero => exact hx0
      | succ n ih =>
        rcases hstep n with ⟨_, heq⟩ | ⟨i, hpos_i, _⟩
        · exact heq.trans ih
        · rw [ih] at hpos_i
          have h0 := Finset.sum_eq_zero_iff.1 hx₀_zero i (Finset.mem_univ i)
          omega
    have hP0 : P x₀ := hphase1 x₀ le_rfl fun _ _ ↦ rfl
    have hae_P : ∀ᵐ x ∂(polyaUrnLaw m x₀), ∀ n : ℕ, P (x n) :=
      hae_const.mono fun x hx n ↦ (hx n) ▸ hP0
    have hmeas : MeasurableSet {x : ℕ → ι → ℕ | ∀ n, P (x n)} := by
      have heq : {x : ℕ → ι → ℕ | ∀ n, P (x n)} =
          ⋂ n : ℕ, (fun x : ℕ → ι → ℕ ↦ x n) ⁻¹' {s | P s} := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun n ↦
        (Set.to_countable _).measurableSet.preimage (measurable_pi_apply n)
    have hcomp_zero : (polyaUrnLaw m x₀) {x : ℕ → ι → ℕ | ∀ n, P (x n)}ᶜ = 0 :=
      ae_iff.1 hae_P
    rw [← compl_compl {x : ℕ → ι → ℕ | ∀ n, P (x n)},
      measure_compl hmeas.compl (measure_ne_top _ _), hcomp_zero, measure_univ, tsub_zero]
    exact zero_lt_one
  have hsmul_law : ∀ (c : ℝ≥0∞) (y : ι → ℕ),
      markovChainLaw (c • Measure.dirac y) (polyaUrnKernel m) = c • polyaUrnLaw m y := by
    intro c y
    rw [Measure.markovChainLaw_eq_comp]
    rw [Measure.bind_smul _ _ (Kernel.aemeasurable _), polyaUrnLaw_def,
      Measure.markovChainLaw_eq_comp]
  have hP_meas : ∀ S : Set (ι → ℕ), MeasurableSet S := fun S ↦ Set.to_countable S |>.measurableSet
  have hevent_eq : {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, P (x n)} =
      ⋃ N : ℕ, {x : ℕ → ι → ℕ | ∀ n ≥ N, P (x n)} := by
    ext x; simp
  rw [hevent_eq] at hevent
  obtain ⟨N, hN⟩ := exists_measure_pos_of_not_measure_iUnion_null (ne_of_gt hevent)
  have hsplit : {x : ℕ → ι → ℕ | ∀ n ≥ N, P (x n)} =
      ⋃ xN : ι → ℕ, {x : ℕ → ι → ℕ | x N = xN ∧ ∀ n ≥ N, P (x n)} := by
    ext x; simp
  rw [hsplit] at hN
  obtain ⟨xN, hxN⟩ := exists_measure_pos_of_not_measure_iUnion_null (ne_of_gt hN)
  have hF_meas : MeasurableSet {y : ℕ → ι → ℕ | ∀ k, P (y k)} := by
    have heq : {y : ℕ → ι → ℕ | ∀ k, P (y k)} =
        ⋂ k : ℕ, (fun y : ℕ → ι → ℕ ↦ y k) ⁻¹' {s | P s} := by
      ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ (hP_meas _).preimage (measurable_pi_apply k)
  have hmarkov_tail : 0 < (polyaUrnLaw m x₀) {x | x N = xN} ∧
      0 < (polyaUrnLaw m xN) {y | ∀ k, P (y k)} := by
    let A : Set (Fin (N + 1) → ι → ℕ) := {v | v (Fin.last N) = xN}
    have hA_meas : MeasurableSet A := (Set.to_countable A).measurableSet
    have hpre_A : (fun (x : ℕ → ι → ℕ) (i : Fin (N + 1)) ↦ x i.1) ⁻¹' A = {x | x N = xN} := by
      ext x; simp [A]
    have hshift := Measure.markovChainLaw_restrict_map_shift_iterate
      (Measure.dirac x₀) (polyaUrnKernel m) N hA_meas
    rw [← polyaUrnLaw_def, hpre_A] at hshift
    have hmap_init : ((polyaUrnLaw m x₀).restrict {x | x N = xN}).map (fun x ↦ x N) =
        (polyaUrnLaw m x₀) {x | x N = xN} • Measure.dirac xN := by
      ext S hS
      rw [Measure.map_apply (measurable_pi_apply N) hS, Measure.restrict_apply
        ((measurable_pi_apply N) hS), smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
      by_cases hxN_S : xN ∈ S
      · have hinter : (fun x : ℕ → ι → ℕ ↦ x N) ⁻¹' S ∩ {x | x N = xN} = {x | x N = xN} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_iff_right_iff_imp]
          intro h; rwa [h]
        simp [hinter, hxN_S]
      · have hinter : (fun x : ℕ → ι → ℕ ↦ x N) ⁻¹' S ∩ {x | x N = xN} = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hS', hN'⟩
          exact hxN_S (hN' ▸ hS')
        simp [hinter, hxN_S]
    rw [hmap_init, hsmul_law] at hshift
    have hF_shift : (shift (ι → ℕ))^[N] ⁻¹' {y | ∀ k, P (y k)} =
        {x : ℕ → ι → ℕ | ∀ n ≥ N, P (x n)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply]
      refine ⟨fun h n hn ↦ ?_, fun h k ↦ h (k + N) (by omega)⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact h k
    have heval := congrArg (fun μ : Measure (ℕ → ι → ℕ) ↦ μ {y | ∀ k, P (y k)}) hshift
    rw [Measure.map_apply (measurable_shift_iterate N) hF_meas,
      Measure.restrict_apply ((measurable_shift_iterate N) hF_meas), hF_shift,
      Set.inter_comm] at heval
    have hinter_eq : {x : ℕ → ι → ℕ | x N = xN} ∩ {x | ∀ n ≥ N, P (x n)} =
        {x | x N = xN ∧ ∀ n ≥ N, P (x n)} := rfl
    rw [hinter_eq, smul_apply, smul_eq_mul] at heval
    rw [heval] at hxN
    exact ⟨pos_iff_ne_zero.2 fun h0 ↦ by simp [h0] at hxN,
      pos_iff_ne_zero.2 fun h0 ↦ by simp [h0] at hxN⟩
  have hPN : P xN := by
    have hne : {x : ℕ → ι → ℕ | x N = xN ∧ ∀ n ≥ N, P (x n)}.Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun hemp ↦ hxN.ne' (by simp [hemp])
    obtain ⟨x, hx1, hx2⟩ := hne
    exact hx1 ▸ hx2 N le_rfl
  obtain ⟨k, hsum, hkzero, hxN_eq⟩ := exists_counts_of_polyaUrnLaw_eval_pos hx₀_zero hmarkov_tail.1
  let L : List ι := drawList i₀ k
  have hlen : L.length = N := (drawList_length i₀ k).trans hsum
  let w : Fin (N + 1) → ι → ℕ := fun r ↦ walkStatesNat m x₀ L r.1
  have hw0 : w 0 = x₀ := walkStatesNat_zero m x₀ L
  have hwN : w (Fin.last N) = xN := by
    funext j
    simp only [w, Fin.val_last]
    rw [walkStatesNat_apply m x₀ L hlen.symm.le j, ← hlen, List.take_length, drawList_count,
      hxN_eq]
  have hw_good : ∀ r : Fin (N + 1), P (w r) := fun r ↦ by
    have hr_le : r.1 ≤ L.length := by omega
    rcases le_or_gt r.1 (k i₀) with hr | hr
    · refine hphase1 (w r) ?_ fun j hj ↦ ?_
      · simp [w, walkStatesNat_apply m x₀ L hr_le i₀]
      · simp only [w]
        rw [walkStatesNat_apply m x₀ L hr_le j]
        have hcnt0 : (L.take r.1).count j = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          obtain ⟨s, hs, hs_eq⟩ := List.mem_iff_getElem.1 hmem
          rw [List.length_take] at hs
          have hs_lt : s < k i₀ := by omega
          have hs_L : s < L.length := by omega
          rw [List.getElem_take] at hs_eq
          have hget := drawList_get_eq_of_lt i₀ k hs_lt hs_L
          exact hj (hs_eq.symm.trans hget)
        simp [hcnt0]
    · refine hphase2 xN (w r) hPN ?_ fun j ↦ ?_
      · simp only [w]
        rw [walkStatesNat_apply m x₀ L hr_le i₀, hxN_eq]
        congr 2
        have hsub : List.replicate (k i₀) i₀ <+: L.take r.1 := by
          have htake : List.replicate (k i₀) i₀ = L.take (k i₀) := by
            simp [L, drawList]
          rw [htake]
          exact List.take_prefix_take_left hr.le
        have hle1 : k i₀ ≤ (L.take r.1).count i₀ := by
          have := List.IsPrefix.sublist hsub |>.count_le i₀
          simpa using this
        have hle2 : (L.take r.1).count i₀ ≤ k i₀ := by
          have := (List.take_sublist r.1 L).count_le i₀
          rwa [drawList_count] at this
        omega
      · simp only [w]
        rw [walkStatesNat_apply m x₀ L hr_le j, hxN_eq]
        have hle : (L.take r.1).count j ≤ k j := by
          have := (List.take_sublist r.1 L).count_le j
          rwa [drawList_count] at this
        dsimp only
        gcongr
  have hw_step_pos : ∀ r : Fin N, 0 < polyaUrnStepPMF m (w r.castSucc) (w r.succ) := fun r ↦ by
    have hrL : r.1 < L.length := by omega
    let c : ι := L[r.1]'hrL
    have hsucc_eq : w r.succ = polyaAdd m (w r.castSucc) c := by
      simp only [w, Fin.val_succ, Fin.val_castSucc]
      exact walkStatesNat_succ_of_lt m x₀ L hrL
    have hc_mem : c ∈ L := List.getElem_mem hrL
    have hkc : 0 < k c := by
      rw [← drawList_count i₀ k c, List.count_pos_iff]
      exact hc_mem
    have hx₀c : 0 < x₀ c := by
      by_contra h0
      have h0' : x₀ c = 0 := by omega
      exact absurd (hkzero c h0') (by omega)
    have hwc_pos : 0 < w r.castSucc c := by
      have hge : x₀ c ≤ w r.castSucc c := by
        simp only [w, Fin.val_castSucc]
        rw [walkStatesNat_apply m x₀ L (by omega) c]
        omega
      omega
    have hsum_ne : ∑ j, w r.castSucc j ≠ 0 := by
      have hle : w r.castSucc c ≤ ∑ j, w r.castSucc j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
      omega
    rw [hsucc_eq, polyaUrnStepPMF_polyaAdd hm hsum_ne c]
    exact ENNReal.div_pos (by exact_mod_cast hwc_pos.ne') (ENNReal.natCast_ne_top _)
  let H : Set (ℕ → ι → ℕ) := (fun (x : ℕ → ι → ℕ) (i : Fin (N + 1)) ↦ x i.1) ⁻¹' {w}
  have hH_pos : 0 < polyaUrnLaw m x₀ H := by
    have hpre : polyaUrnLaw m x₀ H =
        ((polyaUrnLaw m x₀).map fun x (i : Fin (N + 1)) ↦ x i.1) {w} := by
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
    rw [hpre, polyaUrnLaw_map_prefix_apply_singleton, hw0,
      Measure.dirac_apply_of_mem (Set.mem_singleton _), one_mul]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun r _ ↦ (hw_step_pos r).ne')
  have hshift_w := Measure.markovChainLaw_restrict_map_shift_iterate
    (Measure.dirac x₀) (polyaUrnKernel m) N (measurableSet_singleton w)
  rw [← polyaUrnLaw_def] at hshift_w
  have hmap_w : ((polyaUrnLaw m x₀).restrict H).map (fun x ↦ x N) =
      (polyaUrnLaw m x₀ H) • Measure.dirac xN := by
    ext S hS
    rw [Measure.map_apply (measurable_pi_apply N) hS, Measure.restrict_apply
      ((measurable_pi_apply N) hS), smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    by_cases hxN_S : xN ∈ S
    · have hinter : (fun x : ℕ → ι → ℕ ↦ x N) ⁻¹' S ∩ H = H := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, H, Set.mem_singleton_iff,
          and_iff_right_iff_imp]
        intro hx
        have hN_eq : x N = w (Fin.last N) := congrFun hx (Fin.last N)
        rwa [hN_eq, hwN]
      simp [hinter, hxN_S]
    · have hinter : (fun x : ℕ → ι → ℕ ↦ x N) ⁻¹' S ∩ H = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, H, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hS', hx⟩
        have hN_eq : x N = w (Fin.last N) := congrFun hx (Fin.last N)
        rw [hN_eq, hwN] at hS'
        exact hxN_S hS'
      simp [hinter, hxN_S]
  rw [hmap_w, hsmul_law] at hshift_w
  have heval_w := congrArg (fun μ : Measure (ℕ → ι → ℕ) ↦ μ {y | ∀ k, P (y k)}) hshift_w
  have hF_shift : (shift (ι → ℕ))^[N] ⁻¹' {y | ∀ k, P (y k)} =
      {x : ℕ → ι → ℕ | ∀ n ≥ N, P (x n)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply]
    refine ⟨fun h n hn ↦ ?_, fun h k ↦ h (k + N) (by omega)⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
  rw [Measure.map_apply (measurable_shift_iterate N) hF_meas,
    Measure.restrict_apply ((measurable_shift_iterate N) hF_meas), hF_shift,
    smul_apply, smul_eq_mul] at heval_w
  have hsub : {x : ℕ → ι → ℕ | ∀ n ≥ N, P (x n)} ∩ H ⊆ {x : ℕ → ι → ℕ | ∀ n, P (x n)} := by
    intro x ⟨htail, hxH⟩ n
    by_cases hn : n ≤ N
    · have hx_eq : x n = w ⟨n, by omega⟩ := congrFun hxH ⟨n, by omega⟩
      exact hx_eq ▸ hw_good ⟨n, by omega⟩
    · exact htail n (by omega)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [heval_w]
  exact ENNReal.mul_pos hH_pos.ne' hmarkov_tail.2.ne'

/-- Majority specialization of `polyaUrnLaw_pos_forall_of_pos_eventually`. -/
theorem polyaUrnLaw_pos_forall_isMajority_of_pos_eventually {ι : Type*} [Fintype ι]
    {m : ι → ℕ} (hm : ∀ j, 0 < m j) (x₀ : ι → ℕ) (i₀ : ι) (h0 : IsMajority x₀ i₀)
    (hevent : 0 < polyaUrnLaw m x₀ {x | ∃ N, ∀ n ≥ N, IsMajority (x n) i₀}) :
    0 < polyaUrnLaw m x₀ {x | ∀ n, IsMajority (x n) i₀} := by
  classical
  refine polyaUrnLaw_pos_forall_of_pos_eventually hm x₀ i₀
    (P := fun s ↦ IsMajority s i₀) (fun y hyi hyj ↦ ?_)
    (fun xN y hxN hyi hyj ↦ ?_) hevent
  · rw [isMajority_iff] at h0 ⊢
    have hsum : ∑ j ∈ Finset.univ.erase i₀, y j = ∑ j ∈ Finset.univ.erase i₀, x₀ j :=
      Finset.sum_congr rfl fun j hj ↦ hyj j (Finset.mem_erase.1 hj).1
    omega
  · rw [isMajority_iff] at hxN ⊢
    have hsum : ∑ j ∈ Finset.univ.erase i₀, y j ≤ ∑ j ∈ Finset.univ.erase i₀, xN j :=
      Finset.sum_le_sum fun j _ ↦ hyj j
    omega

/-- Plurality specialization of `polyaUrnLaw_pos_forall_of_pos_eventually`. -/
theorem polyaUrnLaw_pos_forall_isPlurality_of_pos_eventually {ι : Type*} [Fintype ι]
    {m : ι → ℕ} (hm : ∀ j, 0 < m j) (x₀ : ι → ℕ) (i₀ : ι) (h0 : IsPlurality x₀ i₀)
    (hevent : 0 < polyaUrnLaw m x₀ {x | ∃ N, ∀ n ≥ N, IsPlurality (x n) i₀}) :
    0 < polyaUrnLaw m x₀ {x | ∀ n, IsPlurality (x n) i₀} := by
  refine polyaUrnLaw_pos_forall_of_pos_eventually hm x₀ i₀
    (P := fun s ↦ IsPlurality s i₀) (fun y hyi hyj ↦ ?_)
    (fun xN y hxN hyi hyj ↦ ?_) hevent
  · intro j hj
    have := h0 j hj
    have := hyj j hj
    omega
  · intro j hj
    have := hxN j hj
    have := hyj j
    omega

end Papers.arxiv_2506_14859

end
