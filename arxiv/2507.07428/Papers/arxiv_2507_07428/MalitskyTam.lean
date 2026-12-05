module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Heinz H. Bauschke, Minh N.
   Dao, Matthew K. Tam, "Relocated Fixed-Point Iterations with Applications to Variable Stepsize
   Resolvent Splitting", arXiv:2507.07428v3, https://arxiv.org/abs/2507.07428v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07428.Preliminaries
public import Papers.arxiv_2507_07428.Resolvents
public import Papers.arxiv_2507_07428.RelocatedIteration
public import Papers.arxiv_2507_07428.DouglasRachford
public import Papers.arxiv_2507_07428.GraphDROperator
public import Papers.arxiv_2507_07428.GraphDR
public import Papers.arxiv_2507_07428.MalitskyTamOp

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Variable Stepsize Malitsky--Tam Resolvent Splitting

Formalization of the second half of Section 5.2 of Atenas, Bauschke, Dao, and Tam
(`arXiv:2507.07428v3`), building on `MalitskyTamOp`:

## Source correspondence

- Graph-induced relocator `mtQ`, frugal relocator `mtRelocator`, coordinate induction
  (`mtRelocator_apply_succ`), explicit Lipschitz bound `mtRelocator_lipConst`, and
  `Proposition 5.5`: `isFixedPointRelocator_mtRelocator`.
- `Algorithm 2` (with initial stepsize `γ 0`; see `README.md`): `IsMalitskyTamSeq`, constructive
  `mtSeq_x`/`mtSeq_w`/`mtSeq_z`, `Proposition 5.6`: `isMalitskyTamSeq_iff`, and `Corollary 5.7`:
  `mt_convergence`.
-/

@[expose] public section

namespace Papers.arxiv_2507_07428

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace Matrix NNReal

section MalitskyTamRelocators

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Strong-recursion helper computing the graph-induced Malitsky--Tam relocator `mtQ`. -/
noncomputable def mtQNat {N : ℕ} (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) (k : ℕ) : X :=
  if hN : 2 ≤ N then
    if hk : k < N - 1 then
      let z := mtZ A γ x
      let corr : X := (((N : ℝ)⁻¹) * (1 - δ / γ)) • (z ⟨0, by omega⟩ - z ⟨N - 1, by omega⟩)
      if k = 0 then
        (δ / γ) • x ⟨0, by omega⟩ + (1 - δ / γ) • z ⟨0, by omega⟩ - corr
      else
        (δ / γ) • (x ⟨k, hk⟩ - x ⟨k - 1, by omega⟩) + mtQNat A δ γ x (k - 1) - corr
    else 0
  else 0
termination_by k

/-- Graph-induced Malitsky--Tam fixed-point relocator `Q_{δ←γ}`. -/
noncomputable def mtQ {N : ℕ} (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) : PiLp 2 fun _ : Fin (N - 1) ↦ X :=
  WithLp.toLp 2 fun j : Fin (N - 1) ↦ mtQNat A δ γ x j.1

theorem mtQ_apply_zero {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    mtQ A δ γ x ⟨0, by omega⟩ =
      (δ / γ) • x ⟨0, by omega⟩ + (1 - δ / γ) • mtZ A γ x ⟨0, by omega⟩ -
        ((N : ℝ)⁻¹ * (1 - δ / γ)) •
          (mtZ A γ x ⟨0, by omega⟩ - mtZ A γ x ⟨N - 1, by omega⟩) := by
  change mtQNat A δ γ x 0 = _
  rw [mtQNat.eq_def]
  simp [hN, show (0 : ℕ) < N - 1 by omega]

theorem mtQ_apply_succ {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) {j : Fin (N - 1)} (hj : 0 < j.1) :
    mtQ A δ γ x j =
      (δ / γ) • (x j - x ⟨j.1 - 1, by omega⟩) + mtQ A δ γ x ⟨j.1 - 1, by omega⟩ -
        ((N : ℝ)⁻¹ * (1 - δ / γ)) •
          (mtZ A γ x ⟨0, by omega⟩ - mtZ A γ x ⟨N - 1, by omega⟩) := by
  change mtQNat A δ γ x j.1 = _
  rw [mtQNat.eq_def]
  simp only [hN, ↓reduceDIte, j.isLt, hj.ne', ↓reduceIte]
  rfl

theorem mtQ_apply {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) (j : Fin (N - 1)) :
    mtQ A δ γ x j =
      (δ / γ) • x j + (1 - δ / γ) • mtZ A γ x ⟨0, by omega⟩ -
        (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) * (1 - δ / γ)) •
          (mtZ A γ x ⟨0, by omega⟩ - mtZ A γ x ⟨N - 1, by omega⟩) := by
  have hnat : ∀ k (hk : k < N - 1), mtQ A δ γ x ⟨k, hk⟩ =
      (δ / γ) • x ⟨k, hk⟩ + (1 - δ / γ) • mtZ A γ x ⟨0, by omega⟩ -
        (((k + 1 : ℕ) : ℝ) / (N : ℝ) * (1 - δ / γ)) •
          (mtZ A γ x ⟨0, by omega⟩ - mtZ A γ x ⟨N - 1, by omega⟩) := by
    intro k; induction k with
    | zero =>
      intro hk; rw [mtQ_apply_zero hN]; simp [one_div]
    | succ k ih =>
      intro hk
      have hjpos : 0 < (⟨k + 1, hk⟩ : Fin (N - 1)).1 := by dsimp; omega
      have hprev : (⟨(⟨k + 1, hk⟩ : Fin (N - 1)).1 - 1, by omega⟩ : Fin (N - 1)) =
          ⟨k, by omega⟩ := Fin.ext rfl
      rw [mtQ_apply_succ hN A δ γ x hjpos, hprev, ih (by omega)]
      simp only [Nat.cast_add, Nat.cast_one]
      have hcast : (((k + 1 : ℝ) + 1) / (N : ℝ) * (1 - δ / γ)) =
          ((k + 1 : ℝ) / (N : ℝ) * (1 - δ / γ)) + (N : ℝ)⁻¹ * (1 - δ / γ) := by ring
      rw [hcast, add_smul]
      module
  exact hnat j.1 j.isLt

/-- Frugal Malitsky--Tam fixed-point relocator `\tilde{Q}_{δ←γ}`. -/
noncomputable def mtRelocator {N : ℕ} (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) : PiLp 2 fun _ : Fin (N - 1) ↦ X :=
  if h0 : 0 < N - 1 then
    let y0 : X := (δ / γ) • x ⟨0, h0⟩ + (1 - δ / γ) • resolvent (A ⟨0, by omega⟩) γ (x ⟨0, h0⟩)
    WithLp.toLp 2 fun j : Fin (N - 1) ↦
      if j.1 = 0 then y0 else (δ / γ) • (x j - x ⟨0, h0⟩) + y0
  else 0

theorem mtRelocator_def {N : ℕ} (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    mtRelocator A δ γ x = if h0 : 0 < N - 1 then
      let y0 : X := (δ / γ) • x ⟨0, h0⟩ + (1 - δ / γ) • resolvent (A ⟨0, by omega⟩) γ (x ⟨0, h0⟩)
      WithLp.toLp 2 fun j : Fin (N - 1) ↦
        if j.1 = 0 then y0 else (δ / γ) • (x j - x ⟨0, h0⟩) + y0
    else 0 := rfl

@[simp] theorem mtRelocator_self {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) {γ : ℝ}
    (hγ : γ ≠ 0) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    mtRelocator A γ γ x = x := by
  have h0 : 0 < N - 1 := by omega
  ext j; rw [mtRelocator_def, dite_eq_left h0, PiLp.toLp_apply]
  split_ifs with hj0
  · have hj_eq : j = ⟨0, h0⟩ := Fin.ext hj0
    rw [hj_eq]; simp [div_self hγ]
  · simp [div_self hγ]

theorem mtRelocator_apply_zero {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    mtRelocator A δ γ x ⟨0, by omega⟩ =
      (δ / γ) • x ⟨0, by omega⟩ +
        (1 - δ / γ) • resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩) := by
  rw [mtRelocator_def, dite_eq_left (by omega : 0 < N - 1), PiLp.toLp_apply, ite_eq_left rfl]

theorem mtRelocator_apply_pos {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) {j : Fin (N - 1)} (hj : 0 < j.1) :
    mtRelocator A δ γ x j =
      (δ / γ) • (x j - x ⟨0, by omega⟩) + mtRelocator A δ γ x ⟨0, by omega⟩ := by
  rw [mtRelocator_apply_zero hN, mtRelocator_def, dite_eq_left (by omega : 0 < N - 1),
    PiLp.toLp_apply, ite_eq_right hj.ne']

theorem mtRelocator_apply {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) (j : Fin (N - 1)) :
    mtRelocator A δ γ x j =
      (δ / γ) • x j + (1 - δ / γ) • resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩) := by
  by_cases hj : j.1 = 0
  · have heq : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [heq]; exact mtRelocator_apply_zero hN A δ γ x
  · rw [mtRelocator_apply_pos hN A δ γ x (Nat.pos_of_ne_zero hj), mtRelocator_apply_zero hN]
    module

/-- Coordinate induction identity for `mtRelocator`:
`(\tilde{Q}_{δ←γ} x)_j = (δ/γ)(x_j - x_{j-1}) + (\tilde{Q}_{δ←γ} x)_{j-1}`. -/
theorem mtRelocator_apply_succ {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) {j : Fin (N - 1)} (hj : 0 < j.1) :
    mtRelocator A δ γ x j =
      (δ / γ) • (x j - x ⟨j.1 - 1, by omega⟩) + mtRelocator A δ γ x ⟨j.1 - 1, by omega⟩ := by
  rw [mtRelocator_apply hN, mtRelocator_apply hN]; module

/-- Explicit Lipschitz bound `max 1 (δ / γ) + (N - 2) * |1 - δ / γ|` for `mtRelocator`. -/
noncomputable def mtRelocator_lipConst (N : ℕ) (δ γ : ℝ) : ℝ :=
  max 1 (δ / γ) + ((N - 2 : ℕ) : ℝ) * |1 - δ / γ|

theorem mtRelocator_lipConst_def (N : ℕ) (δ γ : ℝ) :
    mtRelocator_lipConst N δ γ = max 1 (δ / γ) + ((N - 2 : ℕ) : ℝ) * |1 - δ / γ| := rfl

/-- The Lipschitz constant `mtRelocator_lipConst N δ γ` is always at least `1`. -/
theorem one_le_mtRelocator_lipConst (N : ℕ) (δ γ : ℝ) : 1 ≤ mtRelocator_lipConst N δ γ :=
  le_add_of_le_of_nonneg (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))

end MalitskyTamRelocators

section Proposition52

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- On `Fix(mtOp A θ γ)`, `mtRelocator A δ γ` agrees with `mtQ A δ γ`. -/
theorem mtRelocator_eq_mtQ_of_mem_fixedPoints {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X)
    {θ : ℝ} (hθ : θ ≠ 0) (δ γ : ℝ) {x : PiLp 2 fun _ : Fin (N - 1) ↦ X}
    (hx : x ∈ Function.fixedPoints (mtOp A θ γ)) :
    mtRelocator A δ γ x = mtQ A δ γ x := by
  obtain ⟨ζ, hζ⟩ := (mem_fixedPoints_mtOp_iff_const hN A hθ γ x).mp hx
  ext j
  rw [mtRelocator_apply hN, mtQ_apply hN, ← mtZ_apply_zero hN A γ x,
    hζ ⟨0, by omega⟩, hζ ⟨N - 1, by omega⟩, sub_self, smul_zero, sub_zero]

private lemma mtQ_eq_graphDRRelocator_of_two (hN : 2 ≤ 2) (A : Fin 2 → X → Set X)
    (δ γ : ℝ) (x : PiLp 2 fun _ : Fin 1 ↦ X) :
    mtQ A δ γ x = graphDRRelocator (mtGraphDRSetting hN) (mtIncidenceMatrix 2) A δ γ x := by
  let G := mtGraphDRSetting hN
  let Z := mtIncidenceMatrix 2
  have hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z :=
    isLaplacianFactor_mtIncidenceMatrix hN
  rw [← kronIdCLM_graphDRRelocator_eq hZ A δ γ x (mtQ A δ γ x)]
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, kronIdCLM_mtIncidenceMatrix_apply,
    kronIdCLM_mtIncidenceMatrix_apply, graphDR_eVec_apply, graphDR_z_mtGraphDRSetting_eq_of_two hN]
  have hdeg0 : G.deg 0 = 1 := mtGraphDRSetting_two_deg hN 0
  have hdeg1 : G.deg 1 = 1 := mtGraphDRSetting_two_deg hN 1
  have hin0 : G.inDeg 0 = 0 := G.inDeg_zero
  have hin1 : G.inDeg 1 = 1 := by
    have hsum := G.sum_inDeg_eq_card; rw [Fin.sum_univ_two, hin0, zero_add] at hsum
    have hcard : G.E.card = 1 := by dsimp only [G]; rw [mtGraphDRSetting_E]; decide
    omega
  have hmt : mtQ A δ γ x 0 = (δ / γ) • x 0 + (1 - δ / γ) • mtZ A γ x 0 -
      ((2 : ℝ)⁻¹ * (1 - δ / γ)) • (mtZ A γ x 0 - mtZ A γ x 1) := mtQ_apply_zero hN A δ γ x
  fin_cases i
  · have hlt : (0 : ℕ) < 2 - 1 := by omega
    dsimp only
    rw [dite_eq_left hlt, dite_eq_right (lt_irrefl 0), sub_zero,
      dite_eq_left hlt, dite_eq_right (lt_irrefl 0), sub_zero]
    rw [show (mtQ A δ γ x).ofLp ⟨0, hlt⟩ = mtQ A δ γ x 0 from rfl,
      show x.ofLp ⟨0, hlt⟩ = x 0 from rfl,
      show (⟨0, by omega⟩ : Fin 2) = 0 from rfl]
    simp only [Fin.sum_univ_two, hdeg0, hdeg1, hin0, hin1,
      Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, mul_zero, mul_one]
    rw [hmt]; module
  · have hnl : ¬ (1 : ℕ) < 2 - 1 := by omega
    dsimp only
    rw [dite_eq_right hnl, dite_eq_left Nat.zero_lt_one, zero_sub,
      dite_eq_right hnl, dite_eq_left Nat.zero_lt_one, zero_sub]
    rw [show (mtQ A δ γ x).ofLp ⟨1 - 1, by omega⟩ = mtQ A δ γ x 0 from rfl,
      show x.ofLp ⟨1 - 1, by omega⟩ = x 0 from rfl,
      show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]
    simp only [Fin.sum_univ_two, hdeg0, hdeg1, hin0, hin1,
      Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, mul_zero, mul_one]
    rw [hmt]; module

private lemma two_smul_mtQ_eq_graphDRRelocator_of_three_le {N : ℕ} (hN : 3 ≤ N)
    (A : Fin N → X → Set X) (δ γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    (2 : ℝ) • mtQ A δ γ x =
      graphDRRelocator (mtGraphDRSetting (by omega : 2 ≤ N)) (mtIncidenceMatrix N) A
        (2 * δ) (2 * γ) ((2 : ℝ) • x) := by
  let G := mtGraphDRSetting (by omega : 2 ≤ N)
  let Z := mtIncidenceMatrix N
  have hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z :=
    isLaplacianFactor_mtIncidenceMatrix (by omega : 2 ≤ N)
  rw [← kronIdCLM_graphDRRelocator_eq hZ A (2 * δ) (2 * γ) ((2 : ℝ) • x)
    ((2 : ℝ) • mtQ A δ γ x)]
  have he : graphDR_eVec G Z A (2 * γ) ((2 : ℝ) • x) =
      WithLp.toLp 2 fun i : Fin N ↦
        (if i.1 = 0 then (2 : ℝ) • mtZ A γ x ⟨0, by omega⟩
          else if i.1 < N - 1 then 0 else -((2 : ℝ) • mtZ A γ x ⟨N - 1, by omega⟩)) -
          (N : ℝ)⁻¹ • ((2 : ℝ) • (mtZ A γ x ⟨0, by omega⟩ - mtZ A γ x ⟨N - 1, by omega⟩)) := by
    have hcoeff : ∀ j : Fin N, ((G.deg j : ℝ) - 2 * (G.inDeg j : ℝ)) •
        graphDR_z G Z A (2 * γ) ((2 : ℝ) • x) j =
        if j.1 = 0 then (2 : ℝ) • mtZ A γ x ⟨0, by omega⟩
        else if j.1 < N - 1 then 0 else -((2 : ℝ) • mtZ A γ x ⟨N - 1, by omega⟩) := fun j ↦ by
      rw [graphDR_z_mtGraphDRSetting_eq_of_three_le hN, mtGraphDRSetting_three_le_deg hN,
        mtGraphDRSetting_three_le_inDeg hN]
      split_ifs with h0 hlt
      · have heq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [heq, show ((2 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ) = 2 by norm_num]
      · simp only [Nat.cast_ofNat, Nat.cast_one]; module
      · have hj_last : j.1 = N - 1 := by have := j.isLt; omega
        have heq : j = ⟨N - 1, by omega⟩ := Fin.ext hj_last
        rw [heq, show ((2 : ℕ) : ℝ) - 2 * ((2 : ℕ) : ℝ) = -2 by norm_num, neg_smul]
    have hsum : ∑ j : Fin N, ((G.deg j : ℝ) - 2 * (G.inDeg j : ℝ)) •
        graphDR_z G Z A (2 * γ) ((2 : ℝ) • x) j =
        (2 : ℝ) • (mtZ A γ x ⟨0, by omega⟩ - mtZ A γ x ⟨N - 1, by omega⟩) := by
      simp_rw [hcoeff]
      let s : Finset (Fin N) := {⟨0, by omega⟩, ⟨N - 1, by omega⟩}
      have hpair : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by
          have h1 : j.1 ≠ 0 := fun h0 ↦
            hj (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
          have h2 : j.1 < N - 1 := by
            have := j.isLt; by_contra hge
            exact hj (Finset.mem_insert.mpr (Or.inr
              (Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega)))))
          simp [h1, h2], Finset.sum_pair hpair]
      simp [show N - 1 ≠ 0 by omega, sub_eq_add_neg]
    ext i; rw [graphDR_eVec_apply, hcoeff i, hsum]
  have hdiv : (2 * δ) / (2 * γ) = δ / γ := mul_div_mul_left δ γ two_ne_zero
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, kronIdCLM_mtIncidenceMatrix_apply,
    kronIdCLM_mtIncidenceMatrix_apply, he, PiLp.toLp_apply, hdiv]
  rcases eq_or_ne i.1 0 with h0 | hi0
  · have hi_lt : i.1 < N - 1 := by omega
    have hnot0 : ¬ 0 < i.1 := by omega
    have hq := mtQ_apply_zero (by omega : 2 ≤ N) A δ γ x
    have hj_eq : (⟨i.1, hi_lt⟩ : Fin (N - 1)) = ⟨0, by omega⟩ := Fin.ext h0
    rw [dite_eq_left hi_lt, dite_eq_right hnot0, sub_zero,
      dite_eq_left hi_lt, dite_eq_right hnot0, sub_zero, ite_eq_left h0]
    simp only [PiLp.smul_apply]
    rw [hj_eq, hq]; module
  · by_cases hi_lt : i.1 < N - 1
    · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hq : mtQ A δ γ x ⟨i.1, hi_lt⟩ =
          (δ / γ) • (x ⟨i.1, hi_lt⟩ - x ⟨i.1 - 1, by omega⟩) +
            mtQ A δ γ x ⟨i.1 - 1, by omega⟩ -
            ((N : ℝ)⁻¹ * (1 - δ / γ)) •
              (mtZ A γ x ⟨0, by omega⟩ - mtZ A γ x ⟨N - 1, by omega⟩) :=
        mtQ_apply_succ (by omega : 2 ≤ N) A δ γ x hpos (j := ⟨i.1, hi_lt⟩)
      rw [dite_eq_left hi_lt, dite_eq_left hpos, dite_eq_left hi_lt, dite_eq_left hpos,
        ite_eq_right hi0, ite_eq_left hi_lt]
      simp only [PiLp.smul_apply]
      rw [hq]; module
    · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hi_eq : i.1 = N - 1 := by have := i.isLt; omega
      have hi_m1 : (⟨i.1 - 1, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hq := mtQ_apply (by omega : 2 ≤ N) A δ γ x ⟨N - 2, by omega⟩
      have hcast : ((((⟨N - 2, by omega⟩ : Fin (N - 1)).1 + 1 : ℕ) : ℝ) / (N : ℝ)) =
          1 - (N : ℝ)⁻¹ := by
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1 : (((⟨N - 2, by omega⟩ : Fin (N - 1)).1 + 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          dsimp; rw [show N - 2 + 1 = N - 1 by omega, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        rw [h1]; field_simp [hN0]
      rw [hcast] at hq
      rw [dite_eq_right hi_lt, dite_eq_left hpos, zero_sub,
        dite_eq_right hi_lt, dite_eq_left hpos, zero_sub,
        ite_eq_right hi0, ite_eq_right hi_lt]
      simp only [PiLp.smul_apply]
      rw [hi_m1, hq]; module

/-- `mtQ` is a fixed-point relocator for `mtOp A θ` on any nonempty `Γ ⊆ (0, ∞)`. -/
theorem isFixedPointRelocator_mtQ [CompleteSpace X] {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {Γ : Set ℝ} (hΓ_ne : Γ.Nonempty) (hΓ_pos : Γ ⊆ Set.Ioi (0 : ℝ))
    {θ : ℝ} (hθ : θ ≠ 0) :
    ∃ L : ℝ → ℝ → ℝ, IsFixedPointRelocator Γ (mtOp A θ) (mtQ A) L := by
  let G := mtGraphDRSetting hN
  let Z := mtIncidenceMatrix N
  have hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z :=
    isLaplacianFactor_mtIncidenceMatrix hN
  rcases eq_or_lt_of_le hN with rfl | hN3
  · refine ⟨fun δ γ ↦ max 1 (graphDR_lipConstExact X G Z δ γ), ?_⟩
    have hQ := isFixedPointRelocator_graphDRRelocator (G := G) hZ hA hΓ_ne hΓ_pos hθ
    have hT : (fun γ ↦ graphDR_op G Z A θ γ) = mtOp A θ := funext fun γ ↦
      funext (graphDR_op_mtGraphDRSetting_eq_of_two hN A θ γ)
    have hQeq : (fun δ γ ↦ graphDRRelocator G Z A δ γ) = mtQ A := funext fun δ ↦
      funext fun γ ↦ funext fun x ↦ (mtQ_eq_graphDRRelocator_of_two hN A δ γ x).symm
    rwa [← hT, ← hQeq]
  · have ⟨γ₀, hγ₀⟩ := hΓ_ne
    let Γ2 : Set ℝ := (fun t ↦ 2 * t) '' Γ
    have hΓ2_ne : Γ2.Nonempty := ⟨2 * γ₀, γ₀, hγ₀, rfl⟩
    have hΓ2_pos : Γ2 ⊆ Set.Ioi (0 : ℝ) := by
      rintro _ ⟨γ, hγ, rfl⟩; exact mul_pos zero_lt_two (hΓ_pos hγ)
    have hQ := isFixedPointRelocator_graphDRRelocator (G := G) hZ hA hΓ2_ne hΓ2_pos
      (mul_ne_zero two_ne_zero hθ)
    let L : ℝ → ℝ → ℝ := fun δ γ ↦ max 1 (graphDR_lipConstExact X G Z (2 * δ) (2 * γ))
    refine ⟨L, hΓ_ne, hΓ_pos, fun γ hγ δ hδ ↦ ?_, fun γ hγ x hx ↦ ?_,
      fun γ hγ δ hδ ε hε x hx ↦ ?_, fun γ hγ δ hδ ↦ ⟨le_max_left _ _, ?_⟩⟩
    · refine ⟨fun x hx ↦ ?_, fun u hu v hv huv ↦ ?_, fun y hy ↦ ?_⟩
      · rw [mem_fixedPoints_mtOp_iff_graphDR_of_three_le hN3]
        have hmaps := hQ.mapsTo ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩
          ((mem_fixedPoints_mtOp_iff_graphDR_of_three_le hN3 A θ γ x).mp hx)
        dsimp only at hmaps
        rwa [← two_smul_mtQ_eq_graphDRRelocator_of_three_le hN3] at hmaps
      · have heq := congrArg ((2 : ℝ) • ·) huv
        rw [two_smul_mtQ_eq_graphDRRelocator_of_three_le hN3,
          two_smul_mtQ_eq_graphDRRelocator_of_three_le hN3] at heq
        have hinj := (hQ.bijOn ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩).injOn
          ((mem_fixedPoints_mtOp_iff_graphDR_of_three_le hN3 A θ γ u).mp hu)
          ((mem_fixedPoints_mtOp_iff_graphDR_of_three_le hN3 A θ γ v).mp hv) heq
        exact smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) hinj
      · obtain ⟨w, hw, hwy⟩ := (hQ.bijOn ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩).surjOn
          ((mem_fixedPoints_mtOp_iff_graphDR_of_three_le hN3 A θ δ y).mp hy)
        dsimp only at hw hwy
        refine ⟨(2⁻¹ : ℝ) • w, (mem_fixedPoints_mtOp_iff_graphDR_of_three_le hN3 A θ γ _).mpr ?_,
          smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) ?_⟩
        · simpa [smul_smul] using hw
        · dsimp only
          rw [two_smul_mtQ_eq_graphDRRelocator_of_three_le hN3]
          simpa [smul_smul] using hwy
    · have hcont2 := hQ.continuousOn ⟨γ, hγ, rfl⟩
        ((mem_fixedPoints_mtOp_iff_graphDR_of_three_le hN3 A θ γ x).mp hx)
      have hcomp := (continuous_const_smul (2⁻¹ : ℝ)).comp_continuousOn
        (hcont2.comp (continuous_const.mul continuous_id).continuousOn fun δ hδ ↦ ⟨δ, hδ, rfl⟩)
      exact hcomp.congr fun δ _ ↦ by
        dsimp only [Function.comp_def, Pi.mul_apply, id_eq]
        rw [← two_smul_mtQ_eq_graphDRRelocator_of_three_le hN3, smul_smul,
          inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
    · refine smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) ?_
      dsimp only
      rw [two_smul_mtQ_eq_graphDRRelocator_of_three_le hN3,
        two_smul_mtQ_eq_graphDRRelocator_of_three_le hN3,
        two_smul_mtQ_eq_graphDRRelocator_of_three_le hN3]
      exact hQ.semigroup ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩ ⟨ε, hε, rfl⟩
        ((mem_fixedPoints_mtOp_iff_graphDR_of_three_le hN3 A θ γ x).mp hx)
    · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _)), dist_eq_norm, dist_eq_norm]
      have hlip := hQ.norm_sub_le ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩ ((2 : ℝ) • u) ((2 : ℝ) • v)
      dsimp only at hlip
      rw [← two_smul_mtQ_eq_graphDRRelocator_of_three_le hN3,
        ← two_smul_mtQ_eq_graphDRRelocator_of_three_le hN3, ← smul_sub, ← smul_sub, norm_smul,
        norm_smul, Real.norm_ofNat] at hlip
      change 2 * ‖mtQ A δ γ u - mtQ A δ γ v‖ ≤ L δ γ * (2 * ‖u - v‖) at hlip
      linarith

/-- Global Lipschitz bound for `mtRelocator`:
`‖mtRelocator A δ γ u - mtRelocator A δ γ v‖ ≤ (max 1 (δ / γ) + (N - 2) * |1 - δ / γ|) * ‖u - v‖`.
-/
theorem norm_mtRelocator_sub_le [CompleteSpace X] {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (u v : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    ‖mtRelocator A δ γ u - mtRelocator A δ γ v‖ ≤ mtRelocator_lipConst N δ γ * ‖u - v‖ := by
  let q : ℝ := δ / γ
  let j₀ : Fin (N - 1) := ⟨0, by omega⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let dJ : X := resolvent (A i₀) γ (u j₀) - resolvent (A i₀) γ (v j₀)
  let a : PiLp 2 fun _ : Fin (N - 1) ↦ X := WithLp.toLp 2 fun j ↦
    if j.1 = 0 then mtRelocator A δ γ u j₀ - mtRelocator A δ γ v j₀ else q • (u j - v j)
  let b : PiLp 2 fun _ : Fin (N - 1) ↦ X := WithLp.toLp 2 fun j ↦
    if j.1 = 0 then 0 else (1 - q) • dJ
  have hsplit : mtRelocator A δ γ u - mtRelocator A δ γ v = a + b := by
    ext j
    rw [PiLp.sub_apply, PiLp.add_apply, mtRelocator_apply hN, mtRelocator_apply hN]
    dsimp only [a, b]
    rw [PiLp.toLp_apply, PiLp.toLp_apply]
    split_ifs with hj0
    · have heq : j = j₀ := Fin.ext hj0
      rw [heq, mtRelocator_apply hN, mtRelocator_apply hN, add_zero]
    · simp only [q, dJ, i₀, j₀]; module
  have ha0 : ‖a j₀‖ ≤ max 1 q * ‖u j₀ - v j₀‖ := by
    dsimp only [a]; rw [PiLp.toLp_apply, ite_eq_left rfl, mtRelocator_apply_zero hN,
      mtRelocator_apply_zero hN, ← resolventRelocator_def, ← resolventRelocator_def]
    have hL := (lipschitzWith_resolventRelocator (hA i₀) hγ hδ).dist_le_mul (u j₀) (v j₀)
    rwa [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _)),
      dist_eq_norm, dist_eq_norm] at hL
  have ha_norm : ‖a‖ ≤ max 1 q * ‖u - v‖ := by
    have hsq : ‖a‖ ^ 2 ≤ (max 1 q * ‖u - v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj0 : j.1 = 0
      · have heq : j = j₀ := Fin.ext hj0
        rw [heq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha0 2
      · dsimp only [a]; rw [PiLp.toLp_apply, ite_eq_right hj0, norm_smul, Real.norm_of_nonneg
          (div_pos hδ hγ).le, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_pos hδ hγ).le (le_max_right 1 q) 2)
          (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg _))
  have hdJ : ‖dJ‖ ≤ ‖u - v‖ := by
    have h1 := ((hA i₀).lipschitzWith_one_resolvent hγ).dist_le_mul (u j₀) (v j₀)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h1
    exact h1.trans (PiLp.norm_apply_le (u - v) j₀)
  have hcard : (Finset.univ.filter fun j : Fin (N - 1) ↦ j.1 ≠ 0).card = N - 2 := by
    have hcomp : Finset.univ.filter (fun j : Fin (N - 1) ↦ j.1 ≠ 0) = Finset.univ \ {j₀} := by
      ext j; simp [Fin.ext_iff, j₀]
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_singleton]
    omega
  have hb_norm : ‖b‖ ≤ ((N - 2 : ℕ) : ℝ) * |1 - q| * ‖u - v‖ := by
    have hsq : ‖b‖ ^ 2 ≤ (((N - 2 : ℕ) : ℝ) * |1 - q| * ‖u - v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ j : Fin (N - 1), ‖b j‖ ^ 2 =
          if j.1 ≠ 0 then (|1 - q| * ‖dJ‖) ^ 2 else 0 := fun j ↦ by
        dsimp only [b]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp [hj0, norm_smul, mul_pow]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
      have hnat_le : ((N - 2 : ℕ) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) ^ 2 := by
        norm_cast; exact Nat.le_self_pow (by norm_num) (N - 2)
      calc ((N - 2 : ℕ) : ℝ) * (|1 - q| * ‖dJ‖) ^ 2
          ≤ ((N - 2 : ℕ) : ℝ) ^ 2 * (|1 - q| * ‖u - v‖) ^ 2 := by gcongr
        _ = (((N - 2 : ℕ) : ℝ) * |1 - q| * ‖u - v‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (norm_nonneg _))
  calc ‖mtRelocator A δ γ u - mtRelocator A δ γ v‖
      = ‖a + b‖ := by rw [hsplit]
    _ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    _ ≤ max 1 q * ‖u - v‖ + ((N - 2 : ℕ) : ℝ) * |1 - q| * ‖u - v‖ := add_le_add ha_norm hb_norm
    _ = mtRelocator_lipConst N δ γ * ‖u - v‖ := by rw [mtRelocator_lipConst_def]; ring

/-- Lipschitz continuity of `mtRelocator A δ γ` with constant `mtRelocator_lipConst N δ γ`. -/
theorem lipschitzWith_mtRelocator [CompleteSpace X] {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (mtRelocator_lipConst N δ γ)) (mtRelocator A δ γ) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ (zero_le_one.trans (one_le_mtRelocator_lipConst N δ γ)),
    dist_eq_norm, dist_eq_norm]
  exact norm_mtRelocator_sub_le hN hA hγ hδ u v

/-- `mtRelocator A` is a fixed-point relocator for `mtOp A θ` (`θ ≠ 0`) on any nonempty
`Γ ⊆ (0, ∞)` with Lipschitz constants `(δ, γ) ↦ mtRelocator_lipConst N δ γ`. -/
theorem isFixedPointRelocator_mtRelocator [CompleteSpace X] {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {Γ : Set ℝ} (hΓ_ne : Γ.Nonempty) (hΓ_pos : Γ ⊆ Set.Ioi (0 : ℝ))
    {θ : ℝ} (hθ : θ ≠ 0) :
    IsFixedPointRelocator Γ (mtOp A θ) (mtRelocator A)
      (fun δ γ ↦ mtRelocator_lipConst N δ γ) := by
  obtain ⟨L, hQ⟩ := isFixedPointRelocator_mtQ hN hA hΓ_ne hΓ_pos hθ
  exact hQ.congr_fixedPoints
    (fun γ _ δ _ _ hx ↦ mtRelocator_eq_mtQ_of_mem_fixedPoints hN A hθ δ γ hx)
    (fun γ hγ δ hδ ↦ ⟨one_le_mtRelocator_lipConst N δ γ,
      lipschitzWith_mtRelocator hN hA (hΓ_pos hγ) (hΓ_pos hδ)⟩)

/-- Summability of `mtRelocator_lipConst N (γ (n + 1)) (γ n) - 1` under the positive-part
stepsize summability hypothesis. -/
theorem summable_mtRelocator_lip_sub_one (N : ℕ) {γ : ℕ → ℝ} {γbar : ℝ}
    (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγbar : 0 < γbar) (hγ_lim : Tendsto γ atTop (𝓝 γbar))
    (hγ_sum : Summable (fun n : ℕ ↦ max 0 (γ (n + 1) - γ n))) :
    Summable (fun n : ℕ ↦ mtRelocator_lipConst N (γ (n + 1)) (γ n) - 1) := by
  obtain ⟨γ_low, hlow_pos, hγ_low⟩ := exists_pos_le_of_tendsto_pos hγ_pos hγ_lim hγbar
  have hdiv_sum := summable_max_zero_div_sub_one ⟨γ_low, hlow_pos, hγ_low⟩ hγ_sum
  obtain ⟨_, -, _, habs_sum⟩ :=
    (summable_max_zero_sub_iff_bounded_summable_abs ⟨γ_low, hlow_pos, hγ_low⟩).mp hγ_sum
  refine Summable.of_nonneg_of_le (fun _ ↦ sub_nonneg.mpr (one_le_mtRelocator_lipConst N _ _))
    (fun n ↦ ?_) (hdiv_sum.add (habs_sum.mul_left (((N - 2 : ℕ) : ℝ) * γ_low⁻¹)))
  have hγn_pos : 0 < γ n := hγ_pos n
  have habs : |1 - γ (n + 1) / γ n| ≤ γ_low⁻¹ * |γ (n + 1) - γ n| := by
    rw [show 1 - γ (n + 1) / γ n = (γ n - γ (n + 1)) / γ n by field_simp [hγn_pos.ne'],
      abs_div, abs_of_pos hγn_pos, abs_sub_comm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hlow_pos (hγ_low n)) (abs_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg (N - 2) : (0 : ℝ) ≤ _)
  rw [mtRelocator_lipConst_def]; linarith

end Proposition52

section MalitskyTamAlgorithm

section Definitions

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Variable-stepsize Malitsky--Tam resolvent-splitting iteration predicate: initializes
`z 0 0 = resolvent (A 0) (γ 0) (x 0 0)` and updates all coordinates `1 ≤ i.1 < N - 1` of
`x (n + 1)`. -/
def IsMalitskyTamSeq {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X) (z : ℕ → Fin N → X) : Prop :=
  z 0 ⟨0, by omega⟩ = resolvent (A ⟨0, by omega⟩) (γ 0) (x 0 ⟨0, by omega⟩) ∧
    ∀ n : ℕ,
      (∀ i : Fin N, 0 < i.1 → ∀ hilt : i.1 + 1 < N,
        z n i = resolvent (A i) (γ n)
          (z n ⟨i.1 - 1, by omega⟩ + x n ⟨i.1, by omega⟩ - x n ⟨i.1 - 1, by omega⟩)) ∧
      (z n ⟨N - 1, by omega⟩ = resolvent (A ⟨N - 1, by omega⟩) (γ n)
        (z n ⟨0, by omega⟩ + z n ⟨N - 2, by omega⟩ - x n ⟨N - 2, by omega⟩)) ∧
      (w n = WithLp.toLp 2 fun j : Fin (N - 1) ↦
        x n j + θ • (z n ⟨j.1 + 1, by have := j.isLt; omega⟩ -
          z n ⟨j.1, by have := j.isLt; omega⟩)) ∧
      (z (n + 1) ⟨0, by omega⟩ =
        resolvent (A ⟨0, by omega⟩) (γ n) (w n ⟨0, by omega⟩)) ∧
      (x (n + 1) ⟨0, by omega⟩ = (γ (n + 1) / γ n) • w n ⟨0, by omega⟩ +
        (1 - γ (n + 1) / γ n) • z (n + 1) ⟨0, by omega⟩) ∧
      (∀ i : Fin (N - 1), 1 ≤ i.1 → x (n + 1) i =
        (γ (n + 1) / γ n) • (w n i - w n ⟨0, by omega⟩) + x (n + 1) ⟨0, by omega⟩)

/-- Constructive primary iterate sequence `x_n` for the variable-stepsize Malitsky--Tam splitting
iteration. -/
noncomputable def mtSeq_x {N : ℕ} (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin (N - 1) ↦ X) : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X :=
  relocatedIter (mtRelocator A) (mtOp A θ) γ x₀

/-- Constructive resolvent tuple sequence `z_n` for the variable-stepsize Malitsky--Tam splitting
iteration. -/
noncomputable def mtSeq_z {N : ℕ} (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin (N - 1) ↦ X) (n : ℕ) : Fin N → X :=
  mtZ A (γ n) (mtSeq_x A θ γ x₀ n)

/-- Constructive intermediate iterate sequence `w_n` for the variable-stepsize Malitsky--Tam
splitting iteration. -/
noncomputable def mtSeq_w {N : ℕ} (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin (N - 1) ↦ X) (n : ℕ) : PiLp 2 fun _ : Fin (N - 1) ↦ X :=
  mtOp A θ (γ n) (mtSeq_x A θ γ x₀ n)

end Definitions

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- When `A 0` is maximally monotone and `0 < γ n`, the constructive sequences `mtSeq_{x,w,z}`
satisfy `IsMalitskyTamSeq`. -/
theorem isMalitskyTamSeq_mtSeq {N : ℕ} (hN : 2 ≤ N) {A : Fin N → X → Set X}
    (hA0 : IsMaximalMonotone (A ⟨0, by omega⟩)) (θ : ℝ) {γ : ℕ → ℝ} (hγ : ∀ n : ℕ, 0 < γ n)
    (x₀ : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    IsMalitskyTamSeq hN A θ γ (mtSeq_x A θ γ x₀) (mtSeq_w A θ γ x₀)
      (mtSeq_z A θ γ x₀) := by
  refine ⟨mtZ_apply_zero hN A (γ 0) x₀, fun n ↦ ?_⟩
  have hx_next : mtSeq_x A θ γ x₀ (n + 1) =
      mtRelocator A (γ (n + 1)) (γ n) (mtSeq_w A θ γ x₀ n) := rfl
  have hz_step : mtSeq_z A θ γ x₀ (n + 1) ⟨0, by omega⟩ =
      resolvent (A ⟨0, by omega⟩) (γ n) (mtSeq_w A θ γ x₀ n ⟨0, by omega⟩) := by
    rw [mtSeq_z, mtZ_apply_zero hN, hx_next, mtRelocator_apply_zero hN,
      ← resolventRelocator_def, resolvent_resolventRelocator_eq hA0 (hγ n) (hγ (n + 1))]
  refine ⟨fun i hi hlt ↦ mtZ_apply_mid A (γ n) _ hi hlt, mtZ_apply_last hN A (γ n) _, rfl,
    hz_step, ?_, fun i hi ↦ ?_⟩
  · rw [hx_next, mtRelocator_apply_zero hN, hz_step]
  · rw [hx_next, mtRelocator_apply_pos hN A (γ (n + 1)) (γ n) _ (by omega), ← hx_next]

/-- Existence of a sequence triple `(x, w, z)` satisfying `IsMalitskyTamSeq` from any `x₀`. -/
theorem exists_isMalitskyTamSeq {N : ℕ} (hN : 2 ≤ N) {A : Fin N → X → Set X}
    (hA0 : IsMaximalMonotone (A ⟨0, by omega⟩)) (θ : ℝ) {γ : ℕ → ℝ} (hγ : ∀ n : ℕ, 0 < γ n)
    (x₀ : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    ∃ (x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X) (z : ℕ → Fin N → X),
      x 0 = x₀ ∧ IsMalitskyTamSeq hN A θ γ x w z :=
  ⟨mtSeq_x A θ γ x₀, mtSeq_w A θ γ x₀, mtSeq_z A θ γ x₀, rfl,
    isMalitskyTamSeq_mtSeq hN hA0 θ hγ x₀⟩

/-- Equivalence between `IsMalitskyTamSeq` and the relocated fixed-point iteration
`relocatedIter (mtRelocator A) (mtOp A θ)`. -/
theorem isMalitskyTamSeq_iff {N : ℕ} (hN : 2 ≤ N) {A : Fin N → X → Set X}
    (hA0 : IsMaximalMonotone (A ⟨0, by omega⟩)) {θ : ℝ} {γ : ℕ → ℝ} (hγ : ∀ n : ℕ, 0 < γ n)
    {x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X} {z : ℕ → Fin N → X} :
    IsMalitskyTamSeq hN A θ γ x w z ↔
      ∀ n : ℕ, z n = mtZ A (γ n) (x n) ∧ w n = mtOp A θ (γ n) (x n) ∧
        x (n + 1) = mtRelocator A (γ (n + 1)) (γ n) (w n) := by
  constructor
  · intro hseq
    have hz0 : ∀ n : ℕ, z n ⟨0, by omega⟩ =
        resolvent (A ⟨0, by omega⟩) (γ n) (x n ⟨0, by omega⟩) := fun n ↦ by
      induction n with
      | zero => exact hseq.1
      | succ n _ =>
        obtain ⟨-, -, -, hz_succ, hx0, _⟩ := hseq.2 n
        have hx0_rel : x (n + 1) ⟨0, by omega⟩ =
            resolventRelocator (A ⟨0, by omega⟩) (γ (n + 1)) (γ n) (w n ⟨0, by omega⟩) := by
          rw [hx0, hz_succ, resolventRelocator_def]
        rw [hx0_rel, resolvent_resolventRelocator_eq hA0 (hγ n) (hγ (n + 1)), hz_succ]
    intro n
    obtain ⟨hz_mid, hz_last, hw, hz_succ, hx0, hxi⟩ := hseq.2 n
    have hz_eq : z n = mtZ A (γ n) (x n) := eq_mtZ_of_forall hN (hz0 n) hz_mid hz_last
    have hw_eq : w n = mtOp A θ (γ n) (x n) := by rw [hw, hz_eq, mtOp_def]
    have hx_eq : x (n + 1) = mtRelocator A (γ (n + 1)) (γ n) (w n) := by
      ext j
      by_cases hj : j.1 = 0
      · have heq : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [heq, hx0, hz_succ, mtRelocator_apply_zero hN]
      · rw [hxi j (Nat.pos_of_ne_zero hj), mtRelocator_apply_pos hN A (γ (n + 1)) (γ n) _
          (Nat.pos_of_ne_zero hj), hx0, hz_succ, mtRelocator_apply_zero hN]
    exact ⟨hz_eq, hw_eq, hx_eq⟩
  · intro hform
    refine ⟨by rw [(hform 0).1, mtZ_apply_zero hN], fun n ↦ ?_⟩
    obtain ⟨hz, hw, hx⟩ := hform n
    obtain ⟨hz_succ, -, -⟩ := hform (n + 1)
    have hzn1 : z (n + 1) ⟨0, by omega⟩ =
        resolvent (A ⟨0, by omega⟩) (γ n) (w n ⟨0, by omega⟩) := by
      rw [hz_succ, mtZ_apply_zero hN, hx, mtRelocator_apply_zero hN, ← resolventRelocator_def,
        resolvent_resolventRelocator_eq hA0 (hγ n) (hγ (n + 1))]
    refine ⟨fun i hi hlt ↦ by rw [hz, mtZ_apply_mid A (γ n) _ hi hlt],
      by rw [hz, mtZ_apply_last hN], by rw [hw, hz, mtOp_def], hzn1,
      by rw [hx, mtRelocator_apply_zero hN, hzn1],
      fun i hi ↦ by rw [hx, mtRelocator_apply_pos hN A (γ (n + 1)) (γ n) _ hi, ← hx]⟩

/-- Every sequence satisfying `IsMalitskyTamSeq` coincides with
`relocatedIter (mtRelocator A) (mtOp A θ)`. -/
theorem isMalitskyTamSeq_eq_relocatedIter {N : ℕ} (hN : 2 ≤ N) {A : Fin N → X → Set X}
    (hA0 : IsMaximalMonotone (A ⟨0, by omega⟩)) {θ : ℝ} {γ : ℕ → ℝ} (hγ : ∀ n : ℕ, 0 < γ n)
    {x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X} {z : ℕ → Fin N → X}
    (hseq : IsMalitskyTamSeq hN A θ γ x w z) :
    ∀ n : ℕ, x n = relocatedIter (mtRelocator A) (mtOp A θ) γ (x 0) n ∧
      w n = mtOp A θ (γ n) (relocatedIter (mtRelocator A) (mtOp A θ) γ (x 0) n) := by
  have hform := (isMalitskyTamSeq_iff hN hA0 hγ).mp hseq
  have hx : ∀ n : ℕ, x n = relocatedIter (mtRelocator A) (mtOp A θ) γ (x 0) n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => obtain ⟨-, hw, hx_succ⟩ := hform n; rw [hx_succ, hw, ih, relocatedIter_succ]
  intro n; obtain ⟨-, hw, -⟩ := hform n; exact ⟨hx n, by rw [hw, hx n]⟩

/-- Weak convergence of the variable-stepsize Malitsky--Tam resolvent splitting algorithm
(`N ≥ 2`). -/
theorem mt_convergence {N : ℕ} (hN : 2 ≤ N) {A : Fin N → X → Set X}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hzer : (zeroSet (opSum Finset.univ A)).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : Γ ⊆ Set.Ioi (0 : ℝ)) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {γ : ℕ → ℝ} {γbar : ℝ} (hγ_mem : ∀ n : ℕ, γ n ∈ Γ) (hγbar : γbar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γbar)) (hγ_sum : Summable (fun n : ℕ ↦ max 0 (γ (n + 1) - γ n)))
    {x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X} {z : ℕ → Fin N → X}
    (hseq : IsMalitskyTamSeq hN A θ γ x w z) :
    ∃ x_star ∈ Function.fixedPoints (mtOp A θ γbar),
      Tendsto (fun n ↦ toWeakSpace ℝ _ (x n)) atTop (𝓝 (toWeakSpace ℝ _ x_star)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ (w n)) atTop (𝓝 (toWeakSpace ℝ _ x_star)) ∧
      ∃ z_star ∈ zeroSet (opSum Finset.univ A),
        z_star = resolvent (A ⟨0, by omega⟩) γbar (x_star ⟨0, by omega⟩) ∧
        (∀ i : Fin N, z_star = mtZ A γbar x_star i) ∧
        (∀ i : Fin N,
          Tendsto (fun n ↦ toWeakSpace ℝ X (z n i)) atTop (𝓝 (toWeakSpace ℝ X z_star))) := by
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ hΓ_pos (hγ_mem n)
  have hγbar_pos : 0 < γbar := hΓ_pos hγbar
  have hA0 := hA ⟨0, by omega⟩
  have hQ := isFixedPointRelocator_mtRelocator hN hA ⟨γbar, hγbar⟩ hΓ_pos hθ.1.ne'
  have hFix : ∀ δ ∈ Γ, (Function.fixedPoints (mtOp A θ δ)).Nonempty := fun δ hδ ↦
    nonempty_fixedPoints_mtOp hN hA hθ.1.ne' (hΓ_pos hδ) hzer
  have havg : HasUniformAveraged Γ (mtOp A θ) :=
    ⟨θ, hθ, fun δ hδ ↦ isAveraged_mtOp hN hA hθ (hΓ_pos hδ)⟩
  have hcont : IsJointlyContinuousOn Γ (mtOp A θ) := by
    rw [isJointlyContinuousOn_iff]
    exact (isJointlyContinuousOn_iff.mp (isJointlyContinuousOn_mtOp hN hA θ)).mono
      (Set.prod_mono Subset.rfl hΓ_pos)
  have hL_sum := summable_mtRelocator_lip_sub_one N hγ_pos hγbar_pos hγ_lim hγ_sum
  have hx_eq := isMalitskyTamSeq_eq_relocatedIter hN hA0 hγ_pos hseq
  have hform := (isMalitskyTamSeq_iff hN hA0 hγ_pos).mp hseq
  have hres : Tendsto (fun n ↦ x n - w n) atTop (𝓝 0) :=
    (relocatedIter_tendsto_residual_zero hQ hFix havg hγ_mem hL_sum (x 0)).congr fun n ↦ by
      rw [(hx_eq n).1, (hx_eq n).2]
  obtain ⟨x_star, hx_star_fix, hx_lim, hw_lim⟩ :=
    relocatedIter_exists_mem_tendsto_toWeakSpace hQ hFix havg hcont hγ_mem hγ_lim hγbar hL_sum (x 0)
  have hx_lim' : Tendsto (fun n ↦ toWeakSpace ℝ _ (x n)) atTop (𝓝 (toWeakSpace ℝ _ x_star)) :=
    hx_lim.congr fun n ↦ by rw [← (hx_eq n).1]
  have hw_lim' : Tendsto (fun n ↦ toWeakSpace ℝ _ (w n)) atTop (𝓝 (toWeakSpace ℝ _ x_star)) :=
    hw_lim.congr fun n ↦ by rw [← (hx_eq n).2]
  let G := mtGraphDRSetting hN
  let Z := mtIncidenceMatrix N
  have hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z :=
    isLaplacianFactor_mtIncidenceMatrix hN
  have hshadow : ∃ z_star ∈ zeroSet (opSum Finset.univ A),
      (∀ i : Fin N, z_star = mtZ A γbar x_star i) ∧
      (∀ i : Fin N,
        Tendsto (fun n ↦ toWeakSpace ℝ X (z n i)) atTop (𝓝 (toWeakSpace ℝ X z_star))) := by
    rcases eq_or_lt_of_le hN with rfl | hN3
    · have hx_fix' : x_star ∈ Function.fixedPoints (graphDR_op G Z A θ γbar) := by
        rw [Function.mem_fixedPoints_iff]
        change graphDR_op (mtGraphDRSetting hN) (mtIncidenceMatrix 2) A θ γbar x_star = x_star
        rw [graphDR_op_mtGraphDRSetting_eq_of_two]
        exact hx_star_fix
      obtain ⟨z_star, hz_mem, hz_eq, hz_lim⟩ := graphDR_shadow_convergence (G := G) (z := z)
        hZ hA hθ.1.ne' hγ_pos hγbar_pos hγ_lim
        (fun n ↦ by rw [(hform n).1, graphDR_z_mtGraphDRSetting_eq_of_two hN])
        (fun n ↦ by rw [(hform n).2.1, mtOp_eq_sub_kronIdCLM, (hform n).1])
        hx_fix' hx_lim' hres
      exact ⟨z_star, hz_mem, fun i ↦ by rw [hz_eq i, graphDR_z_mtGraphDRSetting_eq_of_two hN],
        hz_lim⟩
    · have hx_lim2 : Tendsto (fun n ↦ toWeakSpace ℝ _ ((2 : ℝ) • x n)) atTop
          (𝓝 (toWeakSpace ℝ _ ((2 : ℝ) • x_star))) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
        simpa only [map_smul, smul_eq_mul] using
          ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_lim') f).const_mul (2 : ℝ)
      have hres2 : Tendsto (fun n ↦ (2 : ℝ) • x n - (2 : ℝ) • w n) atTop (𝓝 0) := by
        simpa only [smul_sub, smul_zero] using hres.const_smul (2 : ℝ)
      obtain ⟨z_star, hz_mem, hz_eq, hz_lim⟩ := graphDR_shadow_convergence (G := G) (z := z)
        hZ hA (mul_ne_zero two_ne_zero hθ.1.ne') (fun n ↦ mul_pos zero_lt_two (hγ_pos n))
        (mul_pos zero_lt_two hγbar_pos) (hγ_lim.const_mul 2)
        (fun n ↦ by rw [(hform n).1, graphDR_z_mtGraphDRSetting_eq_of_three_le hN3])
        (fun n ↦ by rw [(hform n).2.1, mtOp_eq_sub_kronIdCLM, smul_sub, smul_smul, (hform n).1])
        ((mem_fixedPoints_mtOp_iff_graphDR_of_three_le hN3 A θ γbar x_star).mp hx_star_fix)
        hx_lim2 hres2
      exact ⟨z_star, hz_mem,
        fun i ↦ by rw [hz_eq i, graphDR_z_mtGraphDRSetting_eq_of_three_le hN3], hz_lim⟩
  obtain ⟨z_star, hz_mem, hz_eq, hz_lim⟩ := hshadow
  exact ⟨x_star, hx_star_fix, hx_lim', hw_lim', z_star, hz_mem,
    by rw [hz_eq ⟨0, by omega⟩, mtZ_apply_zero hN], hz_eq, hz_lim⟩

end MalitskyTamAlgorithm

section Witnesses

/-- Joint intended-domain non-vacuity check for `mt_convergence` with `N = 3` operators on `ℝ`
(`A 0 = N_{{1}}`, `A 1 = id`, `A 2 = t ↦ t - 2`) and variable stepsizes
`γ n = 2 - (2⁻¹) ^ n → 2` in `[1, 2]`. -/
theorem mt_convergence_witness (x₀ : PiLp 2 fun _ : Fin 2 ↦ ℝ) :
    let A : Fin 3 → ℝ → Set ℝ := fun i ↦
      if i = 0 then VariationalAnalysis.convexNormalCone ({1} : Set ℝ)
      else if i = 1 then ofFun id
      else ofFun (fun t ↦ t - 2)
    let γ : ℕ → ℝ := fun n ↦ 2 - (2⁻¹ : ℝ) ^ n
    ∃ x_star ∈ Function.fixedPoints (mtOp A (1 / 2 : ℝ) 2),
      Tendsto (fun n ↦ toWeakSpace ℝ _ (mtSeq_x A (1 / 2 : ℝ) γ x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ _ x_star)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ (mtSeq_w A (1 / 2 : ℝ) γ x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ _ x_star)) ∧
      ∃ z_star ∈ zeroSet (opSum Finset.univ A),
        z_star = resolvent (A 0) 2 (x_star 0) ∧
        (∀ i : Fin 3, z_star = mtZ A 2 x_star i) ∧
        (∀ i : Fin 3, Tendsto (fun n ↦ toWeakSpace ℝ ℝ (mtSeq_z A (1 / 2 : ℝ) γ x₀ n i))
          atTop (𝓝 (toWeakSpace ℝ ℝ z_star))) := by
  intro A γ
  have hA : ∀ i : Fin 3, IsMaximalMonotone (A i) := fun i ↦ by
    fin_cases i
    · simpa [A] using isMaximalMonotone_convexNormalCone (Set.singleton_nonempty (1 : ℝ))
        isClosed_singleton (convex_singleton 1)
    · simpa [A] using isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by
        rw [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg _) continuous_id
    · have hmono2 : IsMaximalMonotone (ofFun fun t : ℝ ↦ t - 2) :=
        isMaximalMonotone_ofFun_of_continuous (fun x y ↦ by
          rw [RCLike.inner_apply, conj_trivial, show (x - 2) - (y - 2) = x - y by ring]
          exact mul_self_nonneg _) (continuous_id.sub continuous_const)
      simpa [A] using hmono2
  have hzer : (zeroSet (opSum Finset.univ A)).Nonempty := by
    refine ⟨1, mem_zeroSet_iff.mpr (mem_opSum_iff.mpr ⟨fun i ↦
      if i = 0 then (0 : ℝ) else if i = 1 then (1 : ℝ) else -1, fun i _ ↦ ?_,
      by rw [Fin.sum_univ_three]; norm_num⟩)⟩
    fin_cases i
    · change (0 : ℝ) ∈ VariationalAnalysis.convexNormalCone ({1} : Set ℝ) 1
      exact VariationalAnalysis.mem_convexNormalCone_iff.mpr
        ⟨rfl, fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz, sub_self, inner_zero_right]⟩
    · simp [A]
    · simp [A]; norm_num
  have hγ_mem : ∀ n : ℕ, γ n ∈ Set.Icc (1 : ℝ) 2 := fun n ↦
    ⟨by dsimp only [γ]; linarith [pow_le_one₀ (by norm_num) (by norm_num : (2⁻¹ : ℝ) ≤ 1) (n := n)],
      by dsimp only [γ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]⟩
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ lt_of_lt_of_le zero_lt_one (hγ_mem n).1
  have hγ_lim : Tendsto γ atTop (𝓝 2) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hγ_sum : Summable (fun n : ℕ ↦ max 0 (γ (n + 1) - γ n)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ le_max_left _ _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
        Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n)
    have hd : γ (n + 1) - γ n = (2⁻¹ : ℝ) ^ n / 2 := by dsimp only [γ]; rw [pow_succ]; ring
    rw [hd, max_eq_right (by positivity)]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]
  exact mt_convergence (by omega : 2 ≤ 3) hA hzer (Γ := Set.Icc (1 : ℝ) 2)
    (fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1) ⟨by norm_num, by norm_num⟩
    hγ_mem ⟨by norm_num, by norm_num⟩ hγ_lim hγ_sum
    (isMalitskyTamSeq_mtSeq (by omega : 2 ≤ 3) (hA 0) (1 / 2 : ℝ) hγ_pos x₀)

end Witnesses

end Papers.arxiv_2507_07428
