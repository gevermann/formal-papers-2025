module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. Van Parys,
   "Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
   arXiv:2510.03072, https://arxiv.org/abs/2510.03072v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens and Bart P. G. Van Parys,
"Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
arXiv:2510.03072 (v1), https://arxiv.org/abs/2510.03072v1.
Original paper copyright (c) 2025 Martijn Gösgens, Bart P. G. Van Parys, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2510_03072/README.md for full attribution details.
-/
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient

/-!
# Problem Class, Step-Size Schedules, and Trajectories for Adversarial Subgradient Descent

Core problem class, unified step-size schedule carrier (`StepSchedule N`), and adversarial
subgradient trajectory mechanics for nonsmooth convex optimization under adversarial errors on
real inner product spaces.

## Main declarations

- **Problem class and minimum value**: `Papers.arxiv_2510_03072.minVal`,
  `Papers.arxiv_2510_03072.minVal_eq_of_isMinOn`,
  `Papers.arxiv_2510_03072.minVal_le_of_isMinOn`,
  `Papers.arxiv_2510_03072.problemClass`,
  `Papers.arxiv_2510_03072.mem_problemClass_iff_sq`,
  `Papers.arxiv_2510_03072.abs_sub_le_of_mem_problemClass`,
  `Papers.arxiv_2510_03072.initial_suboptimality_le`.
- **Unified step-size schedules**: `Papers.arxiv_2510_03072.StepSchedule`,
  `Papers.arxiv_2510_03072.StepSchedule.ofFin`,
  `Papers.arxiv_2510_03072.StepSchedule.lastIterate`,
  `Papers.arxiv_2510_03072.StepSchedule.IsValid`,
  `Papers.arxiv_2510_03072.StepSchedule.avgWeight`,
  `Papers.arxiv_2510_03072.StepSchedule.sum_avgWeight`,
  `Papers.arxiv_2510_03072.StepSchedule.tailWeight`,
  `Papers.arxiv_2510_03072.StepSchedule.conicComb`,
  `Papers.arxiv_2510_03072.StepSchedule.conicComb_ofFin`.
- **Adversarial subgradient trajectories**: `Papers.arxiv_2510_03072.trajIterates`,
  `Papers.arxiv_2510_03072.trajIterates_sub_eq`,
  `Papers.arxiv_2510_03072.trajIterates_last_eq_sub_sum_conicComb`,
  `Papers.arxiv_2510_03072.IsAdversarialSubgradTraj`,
  `Papers.arxiv_2510_03072.exists_adversarialSubgradTraj`.

## Source correspondence

Read against `nonsmooth.tex` (`arXiv:2510.03072v1`):
- Section 1;
- Section 2.1.

## Formalization Notes

None in the core carriers; see `Papers/arxiv_2510_03072/Admissible.lean` for admissibility and
step-size errata notes.
-/

@[expose] public section

open Set BigOperators
open scoped InnerProductSpace

namespace Papers.arxiv_2510_03072

/-! ### 1. Problem class `ℱ` and minimum value `f_⋆` -/

section ProblemClass

/-- Global infimum `f_⋆ = inf_{x} f(x)` of an objective `f : E → ℝ`, defined via `sInf`. -/
noncomputable def minVal {E : Type*} (f : E → ℝ) : ℝ := sInf (Set.range f)

/-- Definitional unfolding of `minVal`. -/
theorem minVal_def {E : Type*} (f : E → ℝ) : minVal f = sInf (Set.range f) := rfl

/-- When `xStar` is a global minimizer of `f`, `minVal f = f xStar`. -/
theorem minVal_eq_of_isMinOn {E : Type*} {f : E → ℝ} {xStar : E}
    (h : IsMinOn f Set.univ xStar) : minVal f = f xStar := by
  rw [minVal_def]
  have hbdd : BddBelow (Set.range f) := ⟨f xStar, by rintro _ ⟨y, rfl⟩; exact h (mem_univ y)⟩
  exact le_antisymm (csInf_le hbdd ⟨xStar, rfl⟩)
    (le_csInf ⟨f xStar, xStar, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact h (mem_univ y)))

/-- When `f` attains a global minimum at `xStar`, `minVal f ≤ f x` for every `x : E`. -/
theorem minVal_le_of_isMinOn {E : Type*} {f : E → ℝ} {xStar : E}
    (h : IsMinOn f Set.univ xStar) (x : E) : minVal f ≤ f x :=
  (minVal_eq_of_isMinOn h).trans_le (h (mem_univ x))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Problem class `ℱ(R, L, x₀)` of convex, globally subdifferentiable functions `f : E → ℝ` with
`L`-bounded subgradients and a global minimizer `x_⋆` within distance `R` of `x₀`. -/
def problemClass (R L : ℝ) (x₀ : E) : Set (E → ℝ) :=
  {f | ConvexOn ℝ Set.univ f ∧ Optimization.IsSubdifferentiableOn Set.univ f ∧
    Optimization.HasBoundedSubgradOn Set.univ f L ∧
    ∃ xStar : E, IsMinOn f Set.univ xStar ∧ ‖xStar - x₀‖ ≤ R}

/-- Definitional unfolding of `problemClass`. -/
theorem problemClass_def (R L : ℝ) (x₀ : E) :
    problemClass R L x₀ =
      {f | ConvexOn ℝ Set.univ f ∧ Optimization.IsSubdifferentiableOn Set.univ f ∧
        Optimization.HasBoundedSubgradOn Set.univ f L ∧
        ∃ xStar : E, IsMinOn f Set.univ xStar ∧ ‖xStar - x₀‖ ≤ R} := rfl

@[simp, grind =]
theorem mem_problemClass_iff {R L : ℝ} {x₀ : E} {f : E → ℝ} :
    f ∈ problemClass R L x₀ ↔
      ConvexOn ℝ Set.univ f ∧ Optimization.IsSubdifferentiableOn Set.univ f ∧
        Optimization.HasBoundedSubgradOn Set.univ f L ∧
        ∃ xStar : E, IsMinOn f Set.univ xStar ∧ ‖xStar - x₀‖ ≤ R := Iff.rfl

/-- Squared-norm formulation of membership in `problemClass R L x₀` for `0 ≤ R` and `0 ≤ L`. -/
theorem mem_problemClass_iff_sq {R L : ℝ} {x₀ : E} {f : E → ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    f ∈ problemClass R L x₀ ↔
      ConvexOn ℝ Set.univ f ∧ Optimization.IsSubdifferentiableOn Set.univ f ∧
        (∀ x : E, ∀ g ∈ Optimization.hilbertSubdiff f x, ‖g‖ ^ 2 ≤ L ^ 2) ∧
        ∃ xStar : E, IsMinOn f Set.univ xStar ∧ ‖xStar - x₀‖ ^ 2 ≤ R ^ 2 := by
  rw [mem_problemClass_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [Optimization.hasBoundedSubgradOn_iff]
    refine ⟨fun hb x g hg ↦ sq_le_sq' (by linarith [norm_nonneg g, hb x (mem_univ x) g hg])
      (hb x (mem_univ x) g hg),
      fun hb x _ g hg ↦ nonneg_le_nonneg_of_sq_le_sq hL (by simpa [sq] using hb x g hg)⟩
  · refine exists_congr fun xStar ↦ and_congr_right fun _ ↦
      ⟨fun hr ↦ sq_le_sq' (by linarith [norm_nonneg (xStar - x₀)]) hr,
       fun hr ↦ nonneg_le_nonneg_of_sq_le_sq hR (by simpa [sq] using hr)⟩

/-- Every function `f ∈ problemClass R L x₀` is globally `L`-Lipschitz:
`|f x - f y| ≤ L * ‖x - y‖`. -/
theorem abs_sub_le_of_mem_problemClass {R L : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : f ∈ problemClass R L x₀) (x y : E) : |f x - f y| ≤ L * ‖x - y‖ := by
  obtain ⟨_, hsub, hb, _⟩ := hf
  have hle : ∀ u v : E, f u - f v ≤ L * ‖u - v‖ := fun u v ↦ by
    obtain ⟨g, hg⟩ := hsub u (mem_univ u)
    have h1 := Optimization.mem_hilbertSubdiff_iff.mp hg v
    have h2 := real_inner_le_norm g (u - v)
    have h3 := mul_le_mul_of_nonneg_right (hb u (mem_univ u) g hg) (norm_nonneg (u - v))
    have h4 : -⟪g, v - u⟫_ℝ = ⟪g, u - v⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    linarith
  exact abs_sub_le_iff.mpr ⟨hle x y, by simpa [norm_sub_rev] using hle y x⟩

/-- Initial suboptimality bound `f x₀ - minVal f ≤ R * L` for `f ∈ problemClass R L x₀`. -/
theorem initial_suboptimality_le {R L : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : f ∈ problemClass R L x₀) : f x₀ - minVal f ≤ R * L := by
  have hL : 0 ≤ L := hf.2.2.1.nonneg ⟨x₀, mem_univ x₀⟩ hf.2.1
  obtain ⟨xStar, hmin, hdist⟩ := hf.2.2.2
  rw [minVal_eq_of_isMinOn hmin]
  have hle : f x₀ - f xStar ≤ L * ‖x₀ - xStar‖ :=
    (le_abs_self _).trans (abs_sub_le_of_mem_problemClass hf x₀ xStar)
  rw [norm_sub_rev] at hle
  linarith [mul_le_mul_of_nonneg_left hdist hL]

end ProblemClass

/-! ### 2. Unified step-size schedules (`StepSchedule N`) -/

section StepSchedule

/-- Unified horizon-`N` step-size schedule consisting of stage step sizes `h_0, ..., h_{N-1}` and
terminal averaging weight `h_N ∈ ℝ ∪ {⊤}`, where `⊤` represents `h_N = ∞` (`x_{N+1} = x_N`). -/
@[ext]
structure StepSchedule (N : ℕ) where
  /-- Stage step sizes `h_0, ..., h_{N-1}` used in the iterate updates. -/
  step : Fin N → ℝ
  /-- Terminal averaging weight `h_N ∈ ℝ ∪ {⊤}` (`⊤` selects the last iterate `x_N`). -/
  lastStep : WithTop ℝ

namespace StepSchedule

/-- Finite step-size schedule built from `(h_0, ..., h_N) : Fin (N + 1) → ℝ`. -/
def ofFin {N : ℕ} (h : Fin (N + 1) → ℝ) : StepSchedule N :=
  ⟨fun k ↦ h k.castSucc, (h (Fin.last N) : WithTop ℝ)⟩

/-- Definitional unfolding of `StepSchedule.ofFin`. -/
theorem ofFin_def {N : ℕ} (h : Fin (N + 1) → ℝ) :
    ofFin h = ⟨fun k ↦ h k.castSucc, (h (Fin.last N) : WithTop ℝ)⟩ := rfl

@[simp, grind =]
theorem step_ofFin {N : ℕ} (h : Fin (N + 1) → ℝ) (k : Fin N) :
    (ofFin h).step k = h k.castSucc := rfl

@[simp, grind =]
theorem lastStep_ofFin {N : ℕ} (h : Fin (N + 1) → ℝ) :
    (ofFin h).lastStep = (h (Fin.last N) : WithTop ℝ) := rfl

/-- Last-iterate step-size schedule `(h_0, ..., h_{N-1}, ∞)` with `lastStep = ⊤`. -/
def lastIterate {N : ℕ} (h : Fin N → ℝ) : StepSchedule N := ⟨h, ⊤⟩

/-- Definitional unfolding of `StepSchedule.lastIterate`. -/
theorem lastIterate_def {N : ℕ} (h : Fin N → ℝ) : lastIterate h = ⟨h, ⊤⟩ := rfl

@[simp, grind =]
theorem step_lastIterate {N : ℕ} (h : Fin N → ℝ) (k : Fin N) :
    (lastIterate h).step k = h k := rfl

@[simp, grind =]
theorem lastStep_lastIterate {N : ℕ} (h : Fin N → ℝ) :
    (lastIterate h).lastStep = ⊤ := rfl

/-- Nonnegativity and positive-denominator validity of a `StepSchedule N`: all `step k ≥ 0`, and
when `lastStep = (r : ℝ)`, `0 ≤ r` and `0 < (∑ k, step k) + r`. -/
def IsValid {N : ℕ} (s : StepSchedule N) : Prop :=
  (∀ k : Fin N, 0 ≤ s.step k) ∧
    match s.lastStep with
    | ⊤ => True
    | (r : ℝ) => 0 ≤ r ∧ 0 < (∑ k : Fin N, s.step k) + r

/-- Definitional unfolding of `StepSchedule.IsValid`. -/
theorem isValid_def {N : ℕ} (s : StepSchedule N) :
    s.IsValid = ((∀ k : Fin N, 0 ≤ s.step k) ∧
      match s.lastStep with
      | ⊤ => True
      | (r : ℝ) => 0 ≤ r ∧ 0 < (∑ k : Fin N, s.step k) + r) := rfl

@[simp, grind =]
theorem isValid_ofFin_iff {N : ℕ} {h : Fin (N + 1) → ℝ} :
    (ofFin h).IsValid ↔ (∀ i : Fin (N + 1), 0 ≤ h i) ∧ 0 < ∑ i : Fin (N + 1), h i := by
  rw [isValid_def, ofFin_def, Fin.sum_univ_castSucc]
  exact ⟨fun ⟨hs, hr, hpos⟩ ↦ ⟨fun i ↦ Fin.lastCases hr (fun k ↦ hs k) i, hpos⟩,
    fun ⟨hh, hpos⟩ ↦ ⟨fun k ↦ hh k.castSucc, hh (Fin.last N), hpos⟩⟩

@[simp, grind =]
theorem isValid_lastIterate_iff {N : ℕ} {h : Fin N → ℝ} :
    (lastIterate h).IsValid ↔ ∀ k : Fin N, 0 ≤ h k := by
  simp [isValid_def, lastIterate_def]

/-- Convex averaging weight `w_k` assigned to iterate `x_k` (`k ∈ Fin (N + 1)`) in forming
`x_{N+1}`: normalized by `∑_{i=0}^N h_i` for finite `lastStep = r`, and concentrated at
`Fin.last N` when `lastStep = ⊤`. -/
noncomputable def avgWeight {N : ℕ} (s : StepSchedule N) (k : Fin (N + 1)) : ℝ :=
  match s.lastStep with
  | ⊤ => if k = Fin.last N then 1 else 0
  | (r : ℝ) =>
    (if hk : k.val < N then s.step ⟨k.val, hk⟩ else r) / ((∑ i : Fin N, s.step i) + r)

/-- Definitional unfolding of `StepSchedule.avgWeight`. -/
theorem avgWeight_def {N : ℕ} (s : StepSchedule N) (k : Fin (N + 1)) :
    s.avgWeight k =
      match s.lastStep with
      | ⊤ => if k = Fin.last N then 1 else 0
      | (r : ℝ) =>
        (if hk : k.val < N then s.step ⟨k.val, hk⟩ else r) / ((∑ i : Fin N, s.step i) + r) := rfl

@[simp, grind =]
theorem avgWeight_ofFin {N : ℕ} (h : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    (ofFin h).avgWeight k = h k / ∑ i : Fin (N + 1), h i := by
  rw [avgWeight_def, ofFin_def, Fin.sum_univ_castSucc]
  dsimp only; split_ifs with hk
  · congr 2
  · rw [show k = Fin.last N from Fin.ext (by simp only [Fin.val_last]; omega)]

@[simp, grind =]
theorem avgWeight_lastIterate {N : ℕ} (h : Fin N → ℝ) (k : Fin (N + 1)) :
    (lastIterate h).avgWeight k = if k = Fin.last N then 1 else 0 := rfl

/-- Every averaging weight of a valid step-size schedule is nonnegative. -/
theorem avgWeight_nonneg {N : ℕ} {s : StepSchedule N} (hs : s.IsValid) (k : Fin (N + 1)) :
    0 ≤ s.avgWeight k := by
  obtain ⟨hstep, hlast⟩ := hs
  cases hls : s.lastStep using WithTop.recTopCoe with
  | top => simp only [avgWeight_def, hls]; split_ifs <;> norm_num
  | coe r =>
    simp only [hls] at hlast; simp only [avgWeight_def, hls]
    refine div_nonneg ?_ hlast.2.le
    split_ifs with hk
    · exact hstep ⟨k.val, hk⟩
    · exact hlast.1

/-- The averaging weights of any valid step-size schedule sum to `1`. -/
theorem sum_avgWeight {N : ℕ} {s : StepSchedule N} (hs : s.IsValid) :
    ∑ k : Fin (N + 1), s.avgWeight k = 1 := by
  obtain ⟨_, hlast⟩ := hs
  cases hls : s.lastStep using WithTop.recTopCoe with
  | top => simp [avgWeight_def, hls]
  | coe r =>
    simp only [hls] at hlast
    let h : Fin (N + 1) → ℝ := Fin.snoc s.step r
    have heq : s = ofFin h := by ext k <;> simp [ofFin, h, hls]
    rw [heq]; simp_rw [avgWeight_ofFin, ← Finset.sum_div]
    have hsum : ∑ i : Fin (N + 1), h i = (∑ i : Fin N, s.step i) + r := by
      simp [h, Fin.sum_univ_castSucc]
    exact div_self (by linarith [hlast.2])

/-- Cumulative tail averaging weight `∑_{i = k + 1}^N w_i` strictly after stage `k`. -/
noncomputable def tailWeight {N : ℕ} (s : StepSchedule N) (k : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k.castSucc < i), s.avgWeight i

/-- Definitional unfolding of `StepSchedule.tailWeight`. -/
theorem tailWeight_def {N : ℕ} (s : StepSchedule N) (k : Fin N) :
    s.tailWeight k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k.castSucc < i), s.avgWeight i := rfl

/-- Conic combination weight `α_k = h_k * ∑_{i = k + 1}^N w_i` in
`x_{N+1} = x_0 - ∑ α_k g̃_k`. -/
noncomputable def conicComb {N : ℕ} (s : StepSchedule N) (k : Fin N) : ℝ :=
  s.step k * s.tailWeight k

/-- Definitional unfolding of `StepSchedule.conicComb`. -/
theorem conicComb_def {N : ℕ} (s : StepSchedule N) (k : Fin N) :
    s.conicComb k = s.step k * s.tailWeight k := rfl

@[simp, grind =]
theorem tailWeight_lastIterate {N : ℕ} (h : Fin N → ℝ) (k : Fin N) :
    (lastIterate h).tailWeight k = 1 := by
  rw [tailWeight_def]; simp_rw [avgWeight_lastIterate]
  have hmem : Fin.last N ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k.castSucc < i) := by
    simp [Fin.castSucc_lt_last]
  rw [Finset.sum_ite_eq']; simp [hmem]

@[simp, grind =]
theorem conicComb_lastIterate {N : ℕ} (h : Fin N → ℝ) (k : Fin N) :
    (lastIterate h).conicComb k = h k := by
  rw [conicComb_def, step_lastIterate, tailWeight_lastIterate, mul_one]

/-- Explicit conic-combination formula `α_k = h_k * (∑_{i = k + 1}^N h_i) / (∑_{i = 0}^N h_i)` for
any finite schedule `StepSchedule.ofFin h`. -/
theorem conicComb_ofFin {N : ℕ} (h : Fin (N + 1) → ℝ) (k : Fin N) :
    (ofFin h).conicComb k =
      h k.castSucc *
        (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ k.castSucc < i), h i) /
          ∑ i : Fin (N + 1), h i := by
  rw [conicComb_def, step_ofFin, tailWeight_def]
  simp_rw [avgWeight_ofFin, ← Finset.sum_div, mul_div_assoc]

/-- Every conic-combination coefficient of a valid step-size schedule is nonnegative. -/
theorem conicComb_nonneg {N : ℕ} {s : StepSchedule N} (hs : s.IsValid) (k : Fin N) :
    0 ≤ s.conicComb k :=
  mul_nonneg (hs.1 k) (Finset.sum_nonneg fun i _ ↦ avgWeight_nonneg hs i)

end StepSchedule

end StepSchedule

/-! ### 3. Adversarial subgradient trajectories and conic representation -/

section Trajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma filter_lt_succ {N : ℕ} (k : Fin N) :
    Finset.univ.filter (fun j : Fin N ↦ j.val < k.val + 1) =
      insert k (Finset.univ.filter (fun j : Fin N ↦ j.val < k.val)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Explicit iterate sequence `x : Fin (N + 2) → E` generated from initial point `x₀`, schedule `s`,
and observed corrupted directions `gTilde`: `x_0 = x₀`, `x_{k+1} = x_k - s.step k • gTilde k` for
`k < N`, and `x_{N+1} = ∑_{k=0}^N s.avgWeight k • x_k`. -/
noncomputable def trajIterates {N : ℕ} (s : StepSchedule N) (x₀ : E) (gTilde : Fin N → E) :
    Fin (N + 2) → E :=
  let stage : Fin (N + 1) → E := fun k ↦
    x₀ - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val), s.step j • gTilde j
  Fin.snoc stage (∑ k : Fin (N + 1), s.avgWeight k • stage k)

/-- Definitional unfolding of `trajIterates`. -/
theorem trajIterates_def {N : ℕ} (s : StepSchedule N) (x₀ : E) (gTilde : Fin N → E) :
    trajIterates s x₀ gTilde =
      let stage : Fin (N + 1) → E := fun k ↦
        x₀ - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val), s.step j • gTilde j
      Fin.snoc stage (∑ k : Fin (N + 1), s.avgWeight k • stage k) := rfl

private lemma trajIterates_castSucc_eq {N : ℕ} (s : StepSchedule N) (x₀ : E) (gTilde : Fin N → E)
    (k : Fin (N + 1)) :
    trajIterates s x₀ gTilde k.castSucc =
      x₀ - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val), s.step j • gTilde j := by
  simp [trajIterates_def]

@[simp, grind =]
theorem trajIterates_zero {N : ℕ} (s : StepSchedule N) (x₀ : E) (gTilde : Fin N → E) :
    trajIterates s x₀ gTilde 0 = x₀ := by
  rw [← Fin.castSucc_zero, trajIterates_castSucc_eq]; simp

@[simp, grind =]
theorem trajIterates_castSucc_succ {N : ℕ} (s : StepSchedule N) (x₀ : E) (gTilde : Fin N → E)
    (k : Fin N) :
    trajIterates s x₀ gTilde k.castSucc.succ =
      trajIterates s x₀ gTilde k.castSucc.castSucc - s.step k • gTilde k := by
  rw [← Fin.castSucc_succ, trajIterates_castSucc_eq, trajIterates_castSucc_eq]
  simp only [Fin.val_succ, Fin.val_castSucc, filter_lt_succ k]
  rw [Finset.sum_insert (by simp)]; abel

@[simp, grind =]
theorem trajIterates_last {N : ℕ} (s : StepSchedule N) (x₀ : E) (gTilde : Fin N → E) :
    trajIterates s x₀ gTilde (Fin.last (N + 1)) =
      ∑ k : Fin (N + 1), s.avgWeight k • trajIterates s x₀ gTilde k.castSucc := by
  simp_rw [trajIterates_castSucc_eq]; simp [trajIterates_def]

/-- Pairwise difference of stage iterates: for `i ≤ k` in `Fin (N + 1)`,
`x_k - x_i = - ∑_{i ≤ j < k} h_j • g̃_j`. -/
theorem trajIterates_sub_eq {N : ℕ} (s : StepSchedule N) (x₀ : E) (gTilde : Fin N → E)
    {i k : Fin (N + 1)} (hik : i ≤ k) :
    trajIterates s x₀ gTilde k.castSucc - trajIterates s x₀ gTilde i.castSucc =
      - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.val ≤ j.val ∧ j.val < k.val),
          s.step j • gTilde j := by
  rw [trajIterates_castSucc_eq, trajIterates_castSucc_eq]
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N ↦ j.val < i.val))
      (Finset.univ.filter (fun j : Fin N ↦ i.val ≤ j.val ∧ j.val < k.val)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : Finset.univ.filter (fun j : Fin N ↦ j.val < k.val) =
      Finset.univ.filter (fun j : Fin N ↦ j.val < i.val) ∪
        Finset.univ.filter (fun j : Fin N ↦ i.val ≤ j.val ∧ j.val < k.val) := by
    ext j; have : i.val ≤ k.val := hik
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]; abel

/-- Conic-combination representation of the output iterate: when `s.IsValid`,
`x_{N+1} = x₀ - ∑_{k=0}^{N-1} α_k • g̃_k`. -/
theorem trajIterates_last_eq_sub_sum_conicComb {N : ℕ} {s : StepSchedule N} (hs : s.IsValid)
    (x₀ : E) (gTilde : Fin N → E) :
    trajIterates s x₀ gTilde (Fin.last (N + 1)) =
      x₀ - ∑ k : Fin N, s.conicComb k • gTilde k := by
  rw [trajIterates_last]
  have hx : ∀ i : Fin (N + 1), trajIterates s x₀ gTilde i.castSucc =
      x₀ - ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.castSucc < i), s.step k • gTilde k :=
    fun i ↦ by rw [trajIterates_castSucc_eq]; congr 1
  simp_rw [hx, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, s.sum_avgWeight hs, one_smul]
  congr 1
  have hdouble : ∑ i : Fin (N + 1), s.avgWeight i •
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.castSucc < i), s.step k • gTilde k =
      ∑ i : Fin (N + 1), ∑ k : Fin N,
        if k.castSucc < i then s.avgWeight i • (s.step k • gTilde k) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Finset.smul_sum, Finset.sum_filter]
  rw [hdouble, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_smul, smul_smul, mul_comm, ← StepSchedule.tailWeight_def,
    ← StepSchedule.conicComb_def]

/-- Adversarial subgradient trajectory predicate: `x_0 = x₀`,
`x_{k+1} = x_k - s.step k • (g_k + e_k)` for `k < N`, `x_{N+1} = ∑_{k=0}^N w_k • x_k`, and
`g_k ∈ ∂f(x_k)` for all `k ∈ Fin (N + 2)`. -/
def IsAdversarialSubgradTraj {N : ℕ} (f : E → ℝ) (s : StepSchedule N) (x₀ : E)
    (x g : Fin (N + 2) → E) (e : Fin N → E) : Prop :=
  x 0 = x₀ ∧
    (∀ k : Fin N,
      x k.succ.castSucc = x k.castSucc.castSucc - s.step k • (g k.castSucc.castSucc + e k)) ∧
    x (Fin.last (N + 1)) = ∑ k : Fin (N + 1), s.avgWeight k • x k.castSucc ∧
    ∀ k : Fin (N + 2), g k ∈ Optimization.hilbertSubdiff f (x k)

/-- Definitional unfolding of `IsAdversarialSubgradTraj`. -/
theorem isAdversarialSubgradTraj_def {N : ℕ} (f : E → ℝ) (s : StepSchedule N) (x₀ : E)
    (x g : Fin (N + 2) → E) (e : Fin N → E) :
    IsAdversarialSubgradTraj f s x₀ x g e =
      (x 0 = x₀ ∧
        (∀ k : Fin N,
          x k.succ.castSucc = x k.castSucc.castSucc - s.step k • (g k.castSucc.castSucc + e k)) ∧
        x (Fin.last (N + 1)) = ∑ k : Fin (N + 1), s.avgWeight k • x k.castSucc ∧
        ∀ k : Fin (N + 2), g k ∈ Optimization.hilbertSubdiff f (x k)) := rfl

@[simp, grind =]
theorem isAdversarialSubgradTraj_iff {N : ℕ} {f : E → ℝ} {s : StepSchedule N} {x₀ : E}
    {x g : Fin (N + 2) → E} {e : Fin N → E} :
    IsAdversarialSubgradTraj f s x₀ x g e ↔
      x 0 = x₀ ∧
        (∀ k : Fin N,
          x k.succ.castSucc = x k.castSucc.castSucc - s.step k • (g k.castSucc.castSucc + e k)) ∧
        x (Fin.last (N + 1)) = ∑ k : Fin (N + 1), s.avgWeight k • x k.castSucc ∧
        ∀ k : Fin (N + 2), g k ∈ Optimization.hilbertSubdiff f (x k) := Iff.rfl

/-- Every adversarial subgradient trajectory coincides with `trajIterates` driven by the corrupted
subgradients `fun k ↦ g k.castSucc.castSucc + e k`. -/
theorem IsAdversarialSubgradTraj.eq_trajIterates {N : ℕ} {f : E → ℝ} {s : StepSchedule N}
    {x₀ : E} {x g : Fin (N + 2) → E} {e : Fin N → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g e) :
    x = trajIterates s x₀ (fun k ↦ g k.castSucc.castSucc + e k) := by
  obtain ⟨hx0, hstep, hlast, _⟩ := htraj
  have hcast : ∀ k : Fin (N + 1),
      x k.castSucc = trajIterates s x₀ (fun j ↦ g j.castSucc.castSucc + e j) k.castSucc :=
    Fin.induction (by simpa using hx0) (fun k ih ↦ by
      rw [hstep k, ih, Fin.castSucc_succ, trajIterates_castSucc_succ])
  ext i
  refine Fin.lastCases ?_ hcast i
  rw [hlast, trajIterates_last]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hcast k]

/-- Pairwise difference formula along an adversarial subgradient trajectory. -/
theorem IsAdversarialSubgradTraj.sub_eq {N : ℕ} {f : E → ℝ} {s : StepSchedule N}
    {x₀ : E} {x g : Fin (N + 2) → E} {e : Fin N → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g e) {i k : Fin (N + 1)} (hik : i ≤ k) :
    x k.castSucc - x i.castSucc =
      - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.val ≤ j.val ∧ j.val < k.val),
          s.step j • (g j.castSucc.castSucc + e j) := by
  have heq := congr_fun htraj.eq_trajIterates
  rw [heq k.castSucc, heq i.castSucc, trajIterates_sub_eq _ _ _ hik]

/-- Conic-combination representation `x_{N+1} = x₀ - ∑ α_k • (g_k + e_k)` along any adversarial
subgradient trajectory with valid schedule `s`. -/
theorem IsAdversarialSubgradTraj.final_eq_sub_sum_conicComb {N : ℕ} {f : E → ℝ}
    {s : StepSchedule N} {x₀ : E} {x g : Fin (N + 2) → E} {e : Fin N → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g e) (hs : s.IsValid) :
    x (Fin.last (N + 1)) = x₀ - ∑ k : Fin N, s.conicComb k • (g k.castSucc.castSucc + e k) := by
  rw [congr_fun htraj.eq_trajIterates (Fin.last (N + 1)), trajIterates_last_eq_sub_sum_conicComb hs]

/-- Existence of an adversarial subgradient trajectory for any globally subdifferentiable `f`,
schedule `s`, initial iterate `x₀`, and error sequence `e`. -/
theorem exists_adversarialSubgradTraj {N : ℕ} {f : E → ℝ}
    (hsub : Optimization.IsSubdifferentiableOn Set.univ f) (s : StepSchedule N) (x₀ : E)
    (e : Fin N → E) :
    ∃ x g : Fin (N + 2) → E, IsAdversarialSubgradTraj f s x₀ x g e := by
  classical
  let pickG : E → E := fun z ↦ (hsub z (mem_univ z)).choose
  have hpickG : ∀ z : E, pickG z ∈ Optimization.hilbertSubdiff f z :=
    fun z ↦ (hsub z (mem_univ z)).choose_spec
  let seqX : ℕ → E := fun m ↦
    Nat.rec x₀ (fun k xk ↦
      if hk : k < N then xk - s.step ⟨k, hk⟩ • (pickG xk + e ⟨k, hk⟩) else xk) m
  let xStage : Fin (N + 1) → E := fun k ↦ seqX k.val
  let xLast : E := ∑ k : Fin (N + 1), s.avgWeight k • xStage k
  let x : Fin (N + 2) → E := fun i ↦ if hi : i.val < N + 1 then xStage ⟨i.val, hi⟩ else xLast
  let g : Fin (N + 2) → E := fun i ↦ pickG (x i)
  have hx_cast : ∀ j : Fin (N + 1), x j.castSucc = xStage j := fun j ↦ by
    dsimp [x]; split_ifs with h
    · rfl
    · exact False.elim (h j.isLt)
  have hx_last : x (Fin.last (N + 1)) = xLast := by
    dsimp [x]; split_ifs with h
    · exact False.elim (Nat.lt_irrefl (N + 1) h)
    · rfl
  refine ⟨x, g, ?_, ?_, ?_, fun i ↦ hpickG (x i)⟩
  · change x (0 : Fin (N + 1)).castSucc = x₀
    rw [hx_cast]; simp [xStage, seqX]
  · intro k
    have hg_curr : g k.castSucc.castSucc = pickG (xStage k.castSucc) := by
      dsimp [g]; rw [hx_cast k.castSucc]
    rw [hx_cast k.succ, hx_cast k.castSucc, hg_curr]
    change seqX (k.val + 1) =
      xStage k.castSucc - s.step k • (pickG (xStage k.castSucc) + e k)
    simp only [seqX, k.isLt, ↓reduceDIte]
    rfl
  · rw [hx_last]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hx_cast k]

end Trajectories

end Papers.arxiv_2510_03072
