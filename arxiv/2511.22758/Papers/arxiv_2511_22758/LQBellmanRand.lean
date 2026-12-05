module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anders Rantzer, "Minimax Optimal Adaptive Control for Systems on Cones", arXiv:2511.22758,
https://arxiv.org/abs/2511.22758v1. Original paper copyright (c) 2025 Anders Rantzer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2511.22758/README.md. -/

public import Papers.arxiv_2511_22758.LQBellman

/-!
# Randomized Causal LQ Policies and Theorem 2 Randomized Sufficiency

This module formalizes randomized causal history policies `LQCausalRandLaw n m` and the
randomized-policy sufficiency direction of Theorem 2 (`(ii) => (i)`, `\label{thm:LQ}`) of Anders
Rantzer, *Minimax Optimal Adaptive Control for Systems on Cones* (`arXiv:2511.22758`,
`25cdcArxiv.tex`), without requiring deterministic Dirac-step
attainability, together with bridges between the distribution-lifted Bellman hypothesis and
`lqBellmanStep`/`lqBellmanRHS` plus a `Fin 1` counterexample separating them.

## Main declarations

- `LQCausalRandLaw`, `LQFinitelySupportedLaw.toCausalRandLaw`: randomized causal history control
  laws mapping observed state/input histories `(x₀, …, x_t; u₀, …, u_{t-1})` to finitely supported
  `PMF`s on `EuclideanSpace ℝ m`.
- `lqRandTrajPMF`, `lqRandStepMoment`, `lqRandHistoryZ`, `lqRandAccumCost`,
  `lqRandAccumCost_sub_gain_eq_inner_lqCostMatrix`: closed-loop finite-horizon trajectory measure
  and exact `lqCostMatrix` gain-bound identity.
- `lqBellman_rand_sufficiency`: Theorem 2 randomized-policy sufficiency (`(ii) => (i)`).
- `lqBellmanStep_le_of_distStep`, `lqBellmanRHS_le_of_distStep`, `distStep_of_singleton`:
  bridges between the distribution-lifted Bellman step hypothesis and
  `lqBellmanStep`/`lqBellmanRHS` (equivalent on singletons `{p}`).
- `counterexample_bellmanQ_not_distStep`: explicit `Fin 1` convex hull of two pairs satisfying
  `lqBellmanStep ≤ lqBellmanVal` and `lqBellmanRHS ≤ lqBellmanVal` everywhere while failing the
  distribution-lifted step inequality (`4 > 2 + 1 / 2`).

## Source correspondence

- `LQCausalRandLaw`, `lqRandTrajPMF`, `lqRandAccumCost`: `25cdcArxiv.tex`, `lines 77, 293–297`.
- `lqBellman_rand_sufficiency`: `25cdcArxiv.tex`, Theorem 2 (`\label{thm:LQ}`, `lines 265–301`).
- `lqBellmanStep_le_of_distStep`, `lqBellmanRHS_le_of_distStep`, `distStep_of_singleton`,
  `counterexample_bellmanQ_not_distStep`: comparison between `\label{eqn:BellmanQ}`
  (`lines 285–289`) and the distribution-lifted hypothesis of `lqBellman_rand_sufficiency`.
-/

public section

namespace Papers.arxiv_2511_22758

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### Randomized causal history policies and Theorem 2 randomized sufficiency -/

section RandomizedLQSufficiency

/-- Randomized causal control law with finite support at every stage `t : ℕ`, mapping the observed
state history `(x₀, …, x_t)` and past control actions `(u₀, …, u_{t-1})` to a finitely supported
`PMF` on `EuclideanSpace ℝ m` (`25cdcArxiv.tex`, `lines 77, 293–297`). -/
abbrev LQCausalRandLaw (n m : Type*) : Type _ :=
  ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → (Fin t → EuclideanSpace ℝ m) →
    { p : PMF (EuclideanSpace ℝ m) // p.support.Finite }

/-- Embeds a state-history randomized policy `LQFinitelySupportedLaw n m` into
`LQCausalRandLaw n m`. -/
@[expose] def LQFinitelySupportedLaw.toCausalRandLaw {n m : Type*}
    (μ : LQFinitelySupportedLaw n m) : LQCausalRandLaw n m :=
  fun t xs _ ↦ μ t xs

/-- Definitional formula for `LQFinitelySupportedLaw.toCausalRandLaw`. -/
lemma LQFinitelySupportedLaw.toCausalRandLaw_def {n m : Type*}
    (μ : LQFinitelySupportedLaw n m) :
    μ.toCausalRandLaw = fun t xs _ ↦ μ t xs := rfl

/-- Evaluation formula for `LQFinitelySupportedLaw.toCausalRandLaw`. -/
@[simp, grind =] lemma LQFinitelySupportedLaw.toCausalRandLaw_apply {n m : Type*}
    (μ : LQFinitelySupportedLaw n m) (t : ℕ) (xs : Fin (t + 1) → EuclideanSpace ℝ n)
    (us : Fin t → EuclideanSpace ℝ m) :
    μ.toCausalRandLaw t xs us = μ t xs := rfl

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Closed-loop finite-horizon path distribution of `(x₀, u₀), …, (x_t, u_t)` under a causal
randomized history policy `μ : LQCausalRandLaw n m`. -/
noncomputable def lqRandTrajPMF (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) :
    ∀ t : ℕ, { p : PMF (Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m) //
      p.support.Finite }
  | 0 => pmfFinMap (fun u₀ _ ↦ (0, u₀)) (μ 0 (fun _ ↦ 0) Fin.elim0)
  | t + 1 =>
    pmfFinBind (lqRandTrajPMF mod μ w t) fun τ ↦
      let xNext := eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + w t
      let xHist : Fin (t + 2) → EuclideanSpace ℝ n := Fin.snoc (fun i ↦ (τ i).1) xNext
      let uHist : Fin (t + 1) → EuclideanSpace ℝ m := fun i ↦ (τ i).2
      pmfFinMap (fun uNext ↦ Fin.snoc τ (xNext, uNext)) (μ (t + 1) xHist uHist)

/-- Time-`0` path distribution formula for `lqRandTrajPMF`. -/
lemma lqRandTrajPMF_zero (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) :
    lqRandTrajPMF mod μ w 0 =
      pmfFinMap (fun u₀ _ ↦ (0, u₀)) (μ 0 (fun _ ↦ 0) Fin.elim0) := by rfl

/-- Step `t + 1` recursive path distribution formula for `lqRandTrajPMF`. -/
lemma lqRandTrajPMF_succ (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    lqRandTrajPMF mod μ w (t + 1) =
      pmfFinBind (lqRandTrajPMF mod μ w t) fun τ ↦
        let xNext := eucMulVec mod.A (τ (Fin.last t)).1 +
          eucMulVec mod.B (τ (Fin.last t)).2 + w t
        let xHist : Fin (t + 2) → EuclideanSpace ℝ n := Fin.snoc (fun i ↦ (τ i).1) xNext
        let uHist : Fin (t + 1) → EuclideanSpace ℝ m := fun i ↦ (τ i).2
        pmfFinMap (fun uNext ↦ Fin.snoc τ (xNext, uNext)) (μ (t + 1) xHist uHist) := by rfl

/-- On `μ.toCausalRandLaw`, `lqRandTrajPMF` agrees with `lqTrajPMF`. -/
theorem lqRandTrajPMF_toCausalRandLaw (mod : LQModel n m) (μ : LQFinitelySupportedLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    lqRandTrajPMF mod μ.toCausalRandLaw w t = lqTrajPMF mod μ w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lqRandTrajPMF, lqTrajPMF_succ, ih]
    rfl

/-- Dropping the final step of `lqRandTrajPMF mod μ w (t + 1)` recovers
`lqRandTrajPMF mod μ w t`. -/
theorem lqRandTrajPMF_map_init (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    (lqRandTrajPMF mod μ w (t + 1)).1.map Fin.init = (lqRandTrajPMF mod μ w t).1 := by
  rw [lqRandTrajPMF, pmfFinBind_def, PMF.map_bind]
  conv_lhs => arg 2; ext τ; rw [pmfFinMap_def, PMF.map_comp]
  have hconst : ∀ τ : Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m,
      Fin.init ∘ (fun uNext ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ
        (eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + w t, uNext)) =
      Function.const (EuclideanSpace ℝ m) τ := fun τ ↦ funext fun _ ↦ funext fun i ↦ by
    simp only [Function.comp_apply, Function.const_apply, Fin.init_def, Fin.snoc_castSucc]
  simp_rw [hconst, PMF.map_const, PMF.bind_pure]

/-- Every trajectory in the support of `lqRandTrajPMF mod μ w t` satisfies $x_0 = 0$. -/
theorem lqRandTrajPMF_support_zero (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) :
    ∀ t : ℕ, ∀ τ ∈ (lqRandTrajPMF mod μ w t).1.support, (τ 0).1 = 0 := by
  intro t
  induction t with
  | zero =>
    intro τ hτ
    rw [lqRandTrajPMF_zero, pmfFinMap_def, PMF.mem_support_map_iff] at hτ
    obtain ⟨u₀, _, rfl⟩ := hτ
    rfl
  | succ t ih =>
    intro τ hτ
    rw [lqRandTrajPMF_succ, pmfFinBind_def, PMF.mem_support_bind_iff] at hτ
    obtain ⟨τ₀, hτ₀, hstep⟩ := hτ
    rw [pmfFinMap_def, PMF.mem_support_map_iff] at hstep
    obtain ⟨uNext, _, rfl⟩ := hstep
    simpa only [Fin.snoc_apply_zero] using ih τ₀ hτ₀

/-- Every trajectory in the support of `lqRandTrajPMF mod μ w t` satisfies
$x_{k+1} = Ax_k + Bu_k + w_k$ for all $k : \mathrm{Fin}\, t$. -/
theorem lqRandTrajPMF_support_step (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) :
    ∀ t : ℕ, ∀ τ ∈ (lqRandTrajPMF mod μ w t).1.support, ∀ k : Fin t,
      (τ k.succ).1 = eucMulVec mod.A (τ k.castSucc).1 + eucMulVec mod.B (τ k.castSucc).2 + w k := by
  intro t
  induction t with
  | zero => intro _ _ k; exact k.elim0
  | succ t ih =>
    intro τ hτ k
    rw [lqRandTrajPMF, pmfFinBind_def, PMF.mem_support_bind_iff] at hτ
    obtain ⟨τ₀, hτ₀, hstep⟩ := hτ
    rw [pmfFinMap_def, PMF.mem_support_map_iff] at hstep
    obtain ⟨uNext, _, rfl⟩ := hstep
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
    · have hi := ih τ₀ hτ₀ i
      rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
      simpa only [Fin.val_castSucc] using hi

/-- Expected one-step transition outer product under `lqRandTrajPMF`. -/
noncomputable def lqRandStepMoment (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
  pmfFinExpect (lqRandTrajPMF mod μ w (t + 1))
    (fun τ ↦ Matrix.SymmFrobenius.outerSelf
      (sumTripleLp (τ (Fin.last t).castSucc).1 (τ (Fin.last t).castSucc).2
        (τ (Fin.last (t + 1))).1))

/-- Definitional formula for `lqRandStepMoment`. -/
lemma lqRandStepMoment_def (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    lqRandStepMoment mod μ w t =
      pmfFinExpect (lqRandTrajPMF mod μ w (t + 1))
        (fun τ ↦ Matrix.SymmFrobenius.outerSelf
          (sumTripleLp (τ (Fin.last t).castSucc).1 (τ (Fin.last t).castSucc).2
            (τ (Fin.last (t + 1))).1)) := by rfl

/-- Accumulated transition moment matrix $Z_T$ under `lqRandTrajPMF`. -/
noncomputable def lqRandHistoryZ (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (T : ℕ) : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
  ∑ t ∈ Finset.range T, lqRandStepMoment mod μ w t

/-- Definitional formula for `lqRandHistoryZ`. -/
lemma lqRandHistoryZ_def (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (T : ℕ) :
    lqRandHistoryZ mod μ w T = ∑ t ∈ Finset.range T, lqRandStepMoment mod μ w t := by rfl

/-- `lqRandHistoryZ` vanishes at horizon `T = 0`. -/
@[simp] theorem lqRandHistoryZ_zero (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) :
    lqRandHistoryZ mod μ w 0 = 0 := by simp [lqRandHistoryZ_def]

/-- One-step recurrence for `lqRandHistoryZ`. -/
@[simp] theorem lqRandHistoryZ_succ (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (T : ℕ) :
    lqRandHistoryZ mod μ w (T + 1) =
      lqRandHistoryZ mod μ w T + lqRandStepMoment mod μ w T := by
  simp [lqRandHistoryZ_def, Finset.sum_range_succ]

/-- Expected finite-horizon quadratic cost under `lqRandTrajPMF`. -/
noncomputable def lqRandAccumCost (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T,
    pmfFinExpect (lqRandTrajPMF mod μ w t)
      (fun τ ↦ inner ℝ mod.M
        (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2)))

/-- Definitional formula for `lqRandAccumCost`. -/
lemma lqRandAccumCost_def (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (T : ℕ) :
    lqRandAccumCost mod μ w T =
      ∑ t ∈ Finset.range T,
        pmfFinExpect (lqRandTrajPMF mod μ w t)
          (fun τ ↦ inner ℝ mod.M
            (Matrix.SymmFrobenius.outerSelf
              (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2))) := by rfl

/-- `lqRandAccumCost` vanishes at horizon `T = 0`. -/
@[simp] theorem lqRandAccumCost_zero (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) :
    lqRandAccumCost mod μ w 0 = 0 := by simp [lqRandAccumCost_def]

/-- One-step recurrence for `lqRandAccumCost`. -/
@[simp] theorem lqRandAccumCost_succ (mod : LQModel n m) (μ : LQCausalRandLaw n m)
    (w : ℕ → EuclideanSpace ℝ n) (T : ℕ) :
    lqRandAccumCost mod μ w (T + 1) =
      lqRandAccumCost mod μ w T +
        pmfFinExpect (lqRandTrajPMF mod μ w T)
          (fun τ ↦ inner ℝ mod.M
            (Matrix.SymmFrobenius.outerSelf
              (sumPairLp (τ (Fin.last T)).1 (τ (Fin.last T)).2))) := by
  simp [lqRandAccumCost_def, Finset.sum_range_succ]

/-- Exact horizon-`T` gain-bound identity under `lqRandTrajPMF`:
`lqRandAccumCost mod μ w T - γ^2 * ∑ t ∈ Finset.range T, ‖w t‖^2 = ⟪lqCostMatrix mod γ, Z_T⟫`. -/
theorem lqRandAccumCost_sub_gain_eq_inner_lqCostMatrix (mod : LQModel n m)
    (μ : LQCausalRandLaw n m) (w : ℕ → EuclideanSpace ℝ n) (γ : ℝ) (T : ℕ) :
    lqRandAccumCost mod μ w T - γ ^ 2 * ∑ t ∈ Finset.range T, ‖w t‖ ^ 2 =
      inner ℝ (lqCostMatrix mod γ) (lqRandHistoryZ mod μ w T) := by
  rw [lqRandAccumCost, Finset.mul_sum, ← Finset.sum_sub_distrib, lqRandHistoryZ, inner_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [lqRandStepMoment, inner_pmfFinExpect_right]
  have hcongr : pmfFinExpect (lqRandTrajPMF mod μ w (t + 1))
      (fun τ ↦ inner ℝ (lqCostMatrix mod γ)
        (Matrix.SymmFrobenius.outerSelf (sumTripleLp (τ (Fin.last t).castSucc).1
          (τ (Fin.last t).castSucc).2 (τ (Fin.last (t + 1))).1))) =
      pmfFinExpect (lqRandTrajPMF mod μ w (t + 1))
        (fun τ ↦ inner ℝ mod.M
          (Matrix.SymmFrobenius.outerSelf
            (sumPairLp ((Fin.init τ) (Fin.last t)).1 ((Fin.init τ) (Fin.last t)).2)) +
          (-(γ ^ 2 * ‖w t‖ ^ 2))) := by
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    dsimp only
    congr 1
    rw [inner_lqCostMatrix_outerSelf]
    have hdyn := lqRandTrajPMF_support_step mod μ w (t + 1) τ
      ((lqRandTrajPMF mod μ w (t + 1)).2.mem_toFinset.mp hτ) (Fin.last t)
    simp only [Fin.succ_last, Fin.val_last] at hdyn
    have hres : eucMulVec mod.A (τ (Fin.last t).castSucc).1 +
        eucMulVec mod.B (τ (Fin.last t).castSucc).2 - (τ (Fin.last (t + 1))).1 = -w t := by
      rw [hdyn]; abel
    rw [hres, norm_neg, sub_eq_add_neg]; rfl
  have hinit : pmfFinMap Fin.init (lqRandTrajPMF mod μ w (t + 1)) = lqRandTrajPMF mod μ w t :=
    Subtype.ext (lqRandTrajPMF_map_init mod μ w t)
  have hmap := pmfFinExpect_map Fin.init (lqRandTrajPMF mod μ w (t + 1))
    (fun τ ↦ inner ℝ mod.M
      (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2)))
  rw [hinit] at hmap
  rw [hcongr, pmfFinExpect_add, pmfFinExpect_const, ← hmap, sub_eq_add_neg]

private noncomputable def lqRandEpsDistSelect (Q : Set (LQBellmanPair n m)) (ε : ℝ) (t : ℕ)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n) :
    { r : PMF (EuclideanSpace ℝ m) // r.support.Finite } :=
  @dite { r : PMF (EuclideanSpace ℝ m) // r.support.Finite }
    (∃ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      ∀ ν' : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        lqBellmanDistVal Q Z x ν ≤ lqBellmanDistVal Q Z x ν' + ε / 2 ^ (t + 5))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ pmfFinPure 0)

private lemma lqBellmanDistVal_lqRandEpsDistSelect {Q : Set (LQBellmanPair n m)}
    (hQ_comp : IsCompact Q) {p₀ : LQBellmanPair n m} (hp₀ : p₀ ∈ Q) (hp₀_snd : p₀.snd = 0)
    {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (ν₀ : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite }) :
    lqBellmanDistVal Q Z x (lqRandEpsDistSelect Q ε t Z x) ≤
      lqBellmanDistVal Q Z x ν₀ + ε / 2 ^ (t + 5) := by
  let S : Set ℝ := Set.range fun ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite } ↦
    lqBellmanDistVal Q Z x ν
  have hS_ne : S.Nonempty := ⟨_, ⟨pmfFinPure 0, rfl⟩⟩
  have hS_bdd : BddBelow S := by
    refine ⟨inner ℝ p₀.fst Z, ?_⟩
    rintro _ ⟨ν, rfl⟩
    have hle := le_csSup (bddAbove_lqBellmanDist_image hQ_comp Z x ν) ⟨p₀, hp₀, rfl⟩
    simpa [hp₀_snd] using hle
  obtain ⟨_, ⟨ν, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right (sInf S) (by positivity : (0 : ℝ) < ε / 2 ^ (t + 5)))
  have hex : ∃ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      ∀ ν' : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        lqBellmanDistVal Q Z x ν ≤ lqBellmanDistVal Q Z x ν' + ε / 2 ^ (t + 5) := by
    refine ⟨ν, fun ν' ↦ ?_⟩
    have hinf_le : sInf S ≤ lqBellmanDistVal Q Z x ν' := csInf_le hS_bdd ⟨ν', rfl⟩
    linarith
  rw [lqRandEpsDistSelect, dite_eq_left hex]
  exact hex.choose_spec ν₀

/-- **Theorem 2 randomized-policy sufficiency (`(ii) => (i)`, `\label{thm:LQ}`)**: for any
nonempty compact `Q : Set (LQBellmanPair n m)` containing `(lqCostMatrix mod γ, 0)` for all
`mod ∈ Mset` and satisfying the distribution-lifted Bellman step bound, for every `ε > 0` there
exists a randomized causal control law `μ : LQCausalRandLaw n m` achieving
`lqRandAccumCost mod μ w T ≤ γ^2 * ∑ t ∈ Finset.range T, ‖w t‖^2 + ε` for all `mod ∈ Mset`, all
`w`, and all `T`, with **no** Dirac-step assumption. -/
theorem lqBellman_rand_sufficiency {Mset : Set (LQModel n m)} {γ : ℝ}
    {Q : Set (LQBellmanPair n m)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    (hM_sub : ∀ mod ∈ Mset, lqModelBellmanPair mod γ ∈ Q)
    (hBellmanStepDist : ∀ Z x (ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite })
      (ζ : EuclideanSpace ℝ m → EuclideanSpace ℝ n) (δ : ℝ), 0 < δ →
      ∃ κ : EuclideanSpace ℝ m → { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        pmfFinExpect ν (fun u ↦
          lqBellmanDistVal Q
            (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u)))
            (ζ u) (κ u)) ≤
        lqBellmanDistVal Q Z x ν + δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : LQCausalRandLaw n m, ∀ mod ∈ Mset, ∀ (w : ℕ → EuclideanSpace ℝ n) (T : ℕ),
      lqRandAccumCost mod μ w T ≤ γ ^ 2 * (∑ t ∈ Finset.range T, ‖w t‖ ^ 2) + ε := by
  by_cases hM_ne : Mset.Nonempty
  · obtain ⟨mod₀, hmod₀⟩ := hM_ne
    have hp₀ : lqModelBellmanPair mod₀ γ ∈ Q := hM_sub mod₀ hmod₀
    have hp₀_snd : (lqModelBellmanPair mod₀ γ).snd = 0 := rfl
    let histZ : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → (Fin t → EuclideanSpace ℝ m) →
        Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) := fun t xs us ↦
      ∑ k : Fin t, Matrix.SymmFrobenius.outerSelf
        (sumTripleLp (xs k.castSucc) (us k) (xs k.succ))
    let trajZ : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m) →
        Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) := fun t τ ↦
      histZ t (fun i ↦ (τ i).1) (fun k ↦ (τ k.castSucc).2)
    let μ : LQCausalRandLaw n m := fun t xs us ↦
      lqRandEpsDistSelect Q ε t (histZ t xs us) (xs (Fin.last t))
    refine ⟨μ, fun mod hmod w T ↦ ?_⟩
    have htrajZ_snoc : ∀ (t : ℕ) (τ : Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m)
        (ζ : EuclideanSpace ℝ n) (uNext : EuclideanSpace ℝ m),
        trajZ (t + 1)
            (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ (ζ, uNext)) =
          trajZ t τ + Matrix.SymmFrobenius.outerSelf
            (sumTripleLp (τ (Fin.last t)).1 (τ (Fin.last t)).2 ζ) := by
      intro t τ ζ uNext
      simp only [trajZ, histZ, Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
      · have h1 : ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
            τ (ζ, uNext)) k.castSucc.castSucc).1 = (τ k.castSucc).1 := by
          rw [Fin.snoc_castSucc]
        have h2 : ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
            τ (ζ, uNext)) k.castSucc.castSucc).2 = (τ k.castSucc).2 := by
          rw [Fin.snoc_castSucc]
        have h3 : ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
            τ (ζ, uNext)) k.castSucc.succ).1 = (τ k.succ).1 := by
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
        rw [h1, h2, h3]
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
    have hμ_snoc : ∀ (t : ℕ) (τ : Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m)
        (ζ : EuclideanSpace ℝ n) (uNext : EuclideanSpace ℝ m),
        μ (t + 1)
          (fun i ↦ ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
            τ (ζ, uNext)) i).1)
          (fun k ↦ ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
            τ (ζ, uNext)) k.castSucc).2) =
        lqRandEpsDistSelect Q ε (t + 1)
          (trajZ t τ + Matrix.SymmFrobenius.outerSelf
            (sumTripleLp (τ (Fin.last t)).1 (τ (Fin.last t)).2 ζ)) ζ := by
      intro t τ ζ uNext
      change lqRandEpsDistSelect Q ε (t + 1)
        (trajZ (t + 1)
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ (ζ, uNext)))
        ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
          τ (ζ, uNext)) (Fin.last (t + 1))).1 = _
      rw [htrajZ_snoc, Fin.snoc_last]
    have hstep_gen : ∀ (t : ℕ) (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n))
        (x : EuclideanSpace ℝ n) (ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite }),
        let ζ : EuclideanSpace ℝ m → EuclideanSpace ℝ n :=
          fun u ↦ eucMulVec mod.A x + eucMulVec mod.B u + w t
        pmfFinExpect ν (fun u ↦
          lqBellmanDistVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u)))
            (ζ u)
            (lqRandEpsDistSelect Q ε (t + 1)
              (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u))) (ζ u))) ≤
        lqBellmanDistVal Q Z x ν + ε / 2 ^ (t + 4) := by
      intro t Z x ν
      dsimp only
      let ζ : EuclideanSpace ℝ m → EuclideanSpace ℝ n :=
        fun u ↦ eucMulVec mod.A x + eucMulVec mod.B u + w t
      obtain ⟨κ, hκ⟩ := hBellmanStepDist Z x ν ζ (ε / 2 ^ (t + 6)) (by positivity)
      have hpw : pmfFinExpect ν (fun u ↦
          lqBellmanDistVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u)))
            (ζ u)
            (lqRandEpsDistSelect Q ε (t + 1)
              (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u))) (ζ u))) ≤
          pmfFinExpect ν (fun u ↦
            lqBellmanDistVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u)))
              (ζ u) (κ u) + ε / 2 ^ (t + 6)) := by
        rw [pmfFinExpect_def, pmfFinExpect_def]
        refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact lqBellmanDistVal_lqRandEpsDistSelect hQ_comp hp₀ hp₀_snd hε (t + 1) _ _ (κ u)
      rw [pmfFinExpect_add, pmfFinExpect_const] at hpw
      have hpow : ε / 2 ^ (t + 6) + ε / 2 ^ (t + 6) = ε / 2 ^ (t + 5) := by ring
      have hpow2 : ε / 2 ^ (t + 5) ≤ ε / 2 ^ (t + 4) := by
        have hpos : 0 < ε / 2 ^ (t + 5) := by positivity
        have heq : ε / 2 ^ (t + 4) = 2 * (ε / 2 ^ (t + 5)) := by ring
        linarith
      linarith [hκ]
    have hval_budget : ∀ t : ℕ,
        pmfFinExpect (lqRandTrajPMF mod μ w t) (fun τ ↦
          lqBellmanDistVal Q (trajZ t τ) (τ (Fin.last t)).1
            (μ t (fun i ↦ (τ i).1) (fun k ↦ (τ k.castSucc).2))) ≤
        lqEpsBudget ε (t + 1) := by
      intro t
      induction t with
      | zero =>
        rw [lqRandTrajPMF, pmfFinExpect_map]
        have hle0 : lqBellmanDistVal Q 0 0 (μ 0 (fun _ ↦ 0) Fin.elim0) ≤
            lqEpsBudget ε 1 := by
          have hsel : lqBellmanDistVal Q 0 0 (μ 0 (fun _ ↦ 0) Fin.elim0) ≤
              lqBellmanDistVal Q 0 0 (pmfFinPure 0) + ε / 2 ^ 5 :=
            lqBellmanDistVal_lqRandEpsDistSelect hQ_comp hp₀ hp₀_snd hε 0 0 0 (pmfFinPure 0)
          rw [lqBellmanDistVal_pmfFinPure] at hsel
          rw [lqBellmanVal_zero hQ_ne] at hsel
          have hbud1 : lqEpsBudget ε 1 = ε / 2 ^ 2 := by simp [lqEpsBudget_def]
          have hpow : ε / 2 ^ 5 ≤ ε / 2 ^ 2 := by
            have hpos : 0 < ε / 2 ^ 5 := by positivity
            have heq : ε / 2 ^ 2 = 8 * (ε / 2 ^ 5) := by ring
            linarith
          linarith
        have hconst : pmfFinExpect (μ 0 (fun _ ↦ 0) Fin.elim0) (fun u₀ ↦
            lqBellmanDistVal Q (trajZ 0 (fun _ ↦ (0, u₀)))
              ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) (Fin.last 0)).1
              (μ 0 (fun i ↦ ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) i).1)
                (fun k ↦ ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) k.castSucc).2))) =
            lqBellmanDistVal Q 0 0 (μ 0 (fun _ ↦ 0) Fin.elim0) := by
          have harg : ∀ u₀ : EuclideanSpace ℝ m,
              lqBellmanDistVal Q (trajZ 0 (fun _ ↦ (0, u₀)))
                ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) (Fin.last 0)).1
                (μ 0 (fun i ↦ ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) i).1)
                  (fun k ↦ ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) k.castSucc).2)) =
              lqBellmanDistVal Q 0 0 (μ 0 (fun _ ↦ 0) Fin.elim0) := by
            intro u₀
            have h0 : trajZ 0 (fun _ ↦ (0, u₀)) = 0 := by simp [trajZ, histZ]
            have helim : (fun k : Fin 0 ↦
                ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) k.castSucc).2) = Fin.elim0 :=
              funext fun k ↦ k.elim0
            rw [h0, helim]
          simp_rw [harg]
          exact pmfFinExpect_const _ _
        rw [hconst]
        exact hle0
      | succ t ih =>
        have hbud : lqEpsBudget ε (t + 2) = lqEpsBudget ε (t + 1) + ε / 2 ^ (t + 3) := by
          rw [lqEpsBudget_def, Finset.sum_range_succ, ← lqEpsBudget_def]
        have hpow_bud : ε / 2 ^ (t + 4) ≤ ε / 2 ^ (t + 3) := by
          have hpos : 0 < ε / 2 ^ (t + 4) := by positivity
          have heq : ε / 2 ^ (t + 3) = 2 * (ε / 2 ^ (t + 4)) := by ring
          linarith
        cases t with
        | zero =>
          rw [lqRandTrajPMF, lqRandTrajPMF, pmfFinExpect_bind]
          rw [pmfFinExpect_map]
          have hinner : ∀ u₀ : EuclideanSpace ℝ m,
              pmfFinExpect
                (pmfFinMap (fun u₁ ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
                    (fun _ : Fin 1 ↦ (0, u₀))
                    (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0, u₁))
                  (μ 1 (Fin.snoc (fun _ : Fin 1 ↦ 0)
                      (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0))
                    (fun _ : Fin 1 ↦ u₀)))
                (fun τ₁ ↦ lqBellmanDistVal Q (trajZ 1 τ₁) (τ₁ (Fin.last 1)).1
                  (μ 1 (fun i ↦ (τ₁ i).1) (fun k ↦ (τ₁ k.castSucc).2))) =
              lqBellmanDistVal Q
                (0 + Matrix.SymmFrobenius.outerSelf
                  (sumTripleLp 0 u₀ (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0)))
                (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0)
                (lqRandEpsDistSelect Q ε 1
                  (0 + Matrix.SymmFrobenius.outerSelf
                    (sumTripleLp 0 u₀ (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0)))
                  (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0)) := by
            intro u₀
            rw [pmfFinExpect_map]
            have h0 : trajZ 0 (fun _ : Fin 1 ↦ (0, u₀)) = 0 := by simp [trajZ, histZ]
            have harg : ∀ u₁ : EuclideanSpace ℝ m,
                lqBellmanDistVal Q
                  (trajZ 1 (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
                    (fun _ : Fin 1 ↦ (0, u₀))
                    (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0, u₁)))
                  ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
                    (fun _ : Fin 1 ↦ (0, u₀))
                    (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0, u₁)) (Fin.last 1)).1
                  (μ 1 (fun i ↦ ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
                      (fun _ : Fin 1 ↦ (0, u₀))
                      (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0, u₁)) i).1)
                    (fun k ↦ ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
                      (fun _ : Fin 1 ↦ (0, u₀))
                      (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0, u₁)) k.castSucc).2)) =
                lqBellmanDistVal Q
                  (0 + Matrix.SymmFrobenius.outerSelf
                    (sumTripleLp 0 u₀ (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0)))
                  (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0)
                  (lqRandEpsDistSelect Q ε 1
                    (0 + Matrix.SymmFrobenius.outerSelf
                      (sumTripleLp 0 u₀ (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0)))
                    (eucMulVec mod.A 0 + eucMulVec mod.B u₀ + w 0)) := by
              intro u₁
              rw [htrajZ_snoc, hμ_snoc, Fin.snoc_last, h0]
            simp_rw [harg]
            exact pmfFinExpect_const _ _
          simp_rw [hinner]
          have h0_exp : pmfFinExpect (lqRandTrajPMF mod μ w 0) (fun τ ↦
              lqBellmanDistVal Q (trajZ 0 τ) (τ (Fin.last 0)).1
                (μ 0 (fun i ↦ (τ i).1) (fun k ↦ (τ k.castSucc).2))) =
              lqBellmanDistVal Q 0 0 (μ 0 (fun _ ↦ 0) Fin.elim0) := by
            rw [lqRandTrajPMF, pmfFinExpect_map]
            have harg0 : ∀ u₀ : EuclideanSpace ℝ m,
                lqBellmanDistVal Q (trajZ 0 (fun _ ↦ (0, u₀)))
                  ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) (Fin.last 0)).1
                  (μ 0 (fun i ↦ ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) i).1)
                    (fun k ↦ ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) k.castSucc).2)) =
                lqBellmanDistVal Q 0 0 (μ 0 (fun _ ↦ 0) Fin.elim0) := by
              intro u₀
              have h0 : trajZ 0 (fun _ ↦ (0, u₀)) = 0 := by simp [trajZ, histZ]
              have helim : (fun k : Fin 0 ↦
                  ((fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), u₀)) k.castSucc).2) = Fin.elim0 :=
                funext fun k ↦ k.elim0
              rw [h0, helim]
            simp_rw [harg0]
            exact pmfFinExpect_const _ _
          rw [h0_exp] at ih
          have hst := hstep_gen 0 0 0 (μ 0 (fun _ ↦ 0) Fin.elim0)
          dsimp only at hst
          linarith
        | succ s =>
          conv_lhs => rw [lqRandTrajPMF, pmfFinExpect_bind]
          have hinner_tau : ∀ τ : Fin (s + 2) → EuclideanSpace ℝ n × EuclideanSpace ℝ m,
              let ζ := eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1)
              pmfFinExpect
                (pmfFinMap (fun uNext ↦ Fin.snoc
                    (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ (ζ, uNext))
                  (μ (s + 2) (Fin.snoc (fun i ↦ (τ i).1) ζ) (fun k ↦ (τ k).2)))
                (fun τ' ↦ lqBellmanDistVal Q (trajZ (s + 2) τ') (τ' (Fin.last (s + 2))).1
                  (μ (s + 2) (fun i ↦ (τ' i).1) (fun k ↦ (τ' k.castSucc).2))) =
              lqBellmanDistVal Q
                (trajZ (s + 1) τ + Matrix.SymmFrobenius.outerSelf
                  (sumTripleLp (τ (Fin.last (s + 1))).1 (τ (Fin.last (s + 1))).2 ζ))
                ζ
                (lqRandEpsDistSelect Q ε (s + 2)
                  (trajZ (s + 1) τ + Matrix.SymmFrobenius.outerSelf
                    (sumTripleLp (τ (Fin.last (s + 1))).1 (τ (Fin.last (s + 1))).2 ζ)) ζ) := by
            intro τ
            dsimp only
            rw [pmfFinExpect_map]
            have harg : ∀ uNext : EuclideanSpace ℝ m,
                lqBellmanDistVal Q
                  (trajZ (s + 2) (Fin.snoc
                    (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ
                    (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                      eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1), uNext)))
                  ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ
                    (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                      eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1), uNext))
                    (Fin.last (s + 2))).1
                  (μ (s + 2) (fun i ↦ ((Fin.snoc
                      (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ
                      (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                        eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1), uNext)) i).1)
                    (fun k ↦ ((Fin.snoc
                      (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ
                      (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                        eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1), uNext))
                      k.castSucc).2)) =
                lqBellmanDistVal Q
                  (trajZ (s + 1) τ + Matrix.SymmFrobenius.outerSelf
                    (sumTripleLp (τ (Fin.last (s + 1))).1 (τ (Fin.last (s + 1))).2
                      (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                        eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1))))
                  (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                    eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1))
                  (lqRandEpsDistSelect Q ε (s + 2)
                    (trajZ (s + 1) τ + Matrix.SymmFrobenius.outerSelf
                      (sumTripleLp (τ (Fin.last (s + 1))).1 (τ (Fin.last (s + 1))).2
                        (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                          eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1))))
                    (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                      eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1))) := by
              intro uNext
              rw [htrajZ_snoc, hμ_snoc, Fin.snoc_last]
            simp_rw [harg]
            exact pmfFinExpect_const _ _
          simp_rw [hinner_tau]
          rw [lqRandTrajPMF, pmfFinExpect_bind] at ih ⊢
          have hbound_tau : pmfFinExpect (lqRandTrajPMF mod μ w s) (fun τ₀ ↦
              pmfFinExpect
                (pmfFinMap (fun uNext ↦ Fin.snoc
                    (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀
                    (eucMulVec mod.A (τ₀ (Fin.last s)).1 +
                      eucMulVec mod.B (τ₀ (Fin.last s)).2 + w s, uNext))
                  (μ (s + 1) (Fin.snoc (fun i ↦ (τ₀ i).1)
                      (eucMulVec mod.A (τ₀ (Fin.last s)).1 +
                        eucMulVec mod.B (τ₀ (Fin.last s)).2 + w s))
                    (fun k ↦ (τ₀ k).2)))
                (fun τ ↦ lqBellmanDistVal Q
                  (trajZ (s + 1) τ + Matrix.SymmFrobenius.outerSelf
                    (sumTripleLp (τ (Fin.last (s + 1))).1 (τ (Fin.last (s + 1))).2
                      (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                        eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1))))
                  (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                    eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1))
                  (lqRandEpsDistSelect Q ε (s + 2)
                    (trajZ (s + 1) τ + Matrix.SymmFrobenius.outerSelf
                      (sumTripleLp (τ (Fin.last (s + 1))).1 (τ (Fin.last (s + 1))).2
                        (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                          eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1))))
                    (eucMulVec mod.A (τ (Fin.last (s + 1))).1 +
                      eucMulVec mod.B (τ (Fin.last (s + 1))).2 + w (s + 1))))) ≤
              pmfFinExpect (lqRandTrajPMF mod μ w s) (fun τ₀ ↦
                pmfFinExpect
                  (pmfFinMap (fun uNext ↦ Fin.snoc
                      (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀
                      (eucMulVec mod.A (τ₀ (Fin.last s)).1 +
                        eucMulVec mod.B (τ₀ (Fin.last s)).2 + w s, uNext))
                    (μ (s + 1) (Fin.snoc (fun i ↦ (τ₀ i).1)
                        (eucMulVec mod.A (τ₀ (Fin.last s)).1 +
                          eucMulVec mod.B (τ₀ (Fin.last s)).2 + w s))
                      (fun k ↦ (τ₀ k).2)))
                  (fun τ ↦ lqBellmanDistVal Q (trajZ (s + 1) τ) (τ (Fin.last (s + 1))).1
                    (μ (s + 1) (fun i ↦ (τ i).1) (fun k ↦ (τ k.castSucc).2))) +
                ε / 2 ^ ((s + 1) + 4)) := by
            rw [pmfFinExpect_def, pmfFinExpect_def]
            refine Finset.sum_le_sum fun τ₀ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [pmfFinExpect_map, pmfFinExpect_map]
            let x₁ := eucMulVec mod.A (τ₀ (Fin.last s)).1 +
              eucMulVec mod.B (τ₀ (Fin.last s)).2 + w s
            let Z₁ := trajZ s τ₀ + Matrix.SymmFrobenius.outerSelf
              (sumTripleLp (τ₀ (Fin.last s)).1 (τ₀ (Fin.last s)).2 x₁)
            let ν₁ := μ (s + 1) (Fin.snoc (fun i ↦ (τ₀ i).1) x₁) (fun k ↦ (τ₀ k).2)
            have hst := hstep_gen (s + 1) Z₁ x₁ ν₁
            dsimp only at hst
            have h1_eq : pmfFinExpect ν₁ (fun u ↦
                lqBellmanDistVal Q
                  (trajZ (s + 1) (Fin.snoc
                      (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u)) +
                    Matrix.SymmFrobenius.outerSelf
                      (sumTripleLp ((Fin.snoc
                          (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                          (Fin.last (s + 1))).1
                        ((Fin.snoc
                          (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                          (Fin.last (s + 1))).2
                        (eucMulVec mod.A ((Fin.snoc
                            (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                            (Fin.last (s + 1))).1 +
                          eucMulVec mod.B ((Fin.snoc
                            (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                            (Fin.last (s + 1))).2 + w (s + 1))))
                  (eucMulVec mod.A ((Fin.snoc
                      (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                      (Fin.last (s + 1))).1 +
                    eucMulVec mod.B ((Fin.snoc
                      (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                      (Fin.last (s + 1))).2 + w (s + 1))
                  (lqRandEpsDistSelect Q ε (s + 2)
                    (trajZ (s + 1) (Fin.snoc
                        (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u)) +
                      Matrix.SymmFrobenius.outerSelf
                        (sumTripleLp ((Fin.snoc
                            (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                            (Fin.last (s + 1))).1
                          ((Fin.snoc
                            (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                            (Fin.last (s + 1))).2
                          (eucMulVec mod.A ((Fin.snoc
                              (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                              (Fin.last (s + 1))).1 +
                            eucMulVec mod.B ((Fin.snoc
                              (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                              (Fin.last (s + 1))).2 + w (s + 1))))
                    (eucMulVec mod.A ((Fin.snoc
                        (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                        (Fin.last (s + 1))).1 +
                      eucMulVec mod.B ((Fin.snoc
                        (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                        (Fin.last (s + 1))).2 + w (s + 1)))) =
                pmfFinExpect ν₁ (fun u ↦
                  lqBellmanDistVal Q
                    (Z₁ + Matrix.SymmFrobenius.outerSelf
                      (sumTripleLp x₁ u (eucMulVec mod.A x₁ + eucMulVec mod.B u + w (s + 1))))
                    (eucMulVec mod.A x₁ + eucMulVec mod.B u + w (s + 1))
                    (lqRandEpsDistSelect Q ε (s + 2)
                      (Z₁ + Matrix.SymmFrobenius.outerSelf
                        (sumTripleLp x₁ u (eucMulVec mod.A x₁ + eucMulVec mod.B u + w (s + 1))))
                      (eucMulVec mod.A x₁ + eucMulVec mod.B u + w (s + 1)))) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              have hZ_eq : trajZ (s + 1)
                  (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u)) =
                  Z₁ := htrajZ_snoc s τ₀ x₁ u
              simp only [Fin.snoc_last, hZ_eq]
            have h2_eq : pmfFinExpect ν₁ (fun u ↦
                lqBellmanDistVal Q (trajZ (s + 1)
                    (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u)))
                  ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                    (Fin.last (s + 1))).1
                  (μ (s + 1) (fun i ↦ ((Fin.snoc
                      (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u)) i).1)
                    (fun k ↦ ((Fin.snoc
                      (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                      k.castSucc).2))) =
                lqBellmanDistVal Q Z₁ x₁ ν₁ := by
              have harg : ∀ u : EuclideanSpace ℝ m,
                  lqBellmanDistVal Q (trajZ (s + 1)
                      (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
                        τ₀ (x₁, u)))
                    ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                      (Fin.last (s + 1))).1
                    (μ (s + 1) (fun i ↦ ((Fin.snoc
                        (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u)) i).1)
                      (fun k ↦ ((Fin.snoc
                        (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ₀ (x₁, u))
                        k.castSucc).2)) =
                  lqBellmanDistVal Q Z₁ x₁ ν₁ := by
                intro u
                rw [htrajZ_snoc, hμ_snoc]
                simp only [Fin.snoc_last]
                have hZ_eq := htrajZ_snoc s τ₀ x₁ 0
                dsimp only [ν₁, μ, Z₁]
                rw [← hZ_eq]
                simp only [trajZ, histZ, Fin.snoc_last, Fin.snoc_castSucc]
                have hsnoc1 : ∀ x : Fin (s + 1),
                    (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m)
                      τ₀ (x₁, 0) x.succ).1 =
                      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n)
                        (fun i ↦ (τ₀ i).1) x₁ x.succ := fun x ↦
                  Fin.lastCases (by simp) (fun j ↦ by
                    rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]) x
                simp_rw [hsnoc1]
              simp_rw [harg]
              exact pmfFinExpect_const _ _
            rw [h1_eq, h2_eq]
            exact hst
          rw [pmfFinExpect_add, pmfFinExpect_const] at hbound_tau
          linarith
    have hZ_exp : lqRandHistoryZ mod μ w T = pmfFinExpect (lqRandTrajPMF mod μ w T) (trajZ T) := by
      induction T with
      | zero => simp [lqRandHistoryZ, trajZ, histZ, Finset.univ_eq_empty]
      | succ s ih =>
        rw [lqRandHistoryZ, Finset.sum_range_succ, ← lqRandHistoryZ, ih, lqRandStepMoment]
        have hcast := pmfFinExpect_map Fin.init (lqRandTrajPMF mod μ w (s + 1)) (trajZ s)
        have hinit : pmfFinMap Fin.init (lqRandTrajPMF mod μ w (s + 1)) =
            lqRandTrajPMF mod μ w s :=
          Subtype.ext (lqRandTrajPMF_map_init mod μ w s)
        rw [hinit] at hcast
        rw [hcast, ← pmfFinExpect_add]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        dsimp only
        congr 1
        simp only [trajZ, histZ, Fin.sum_univ_castSucc, Fin.init_def]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
        · have h1 : k.castSucc.castSucc = (Fin.castLE (Nat.le_succ s) k).castSucc := Fin.ext rfl
          have h2 : k.succ.castSucc = k.castSucc.succ := Fin.ext rfl
          rw [h1, h2]
        · have h3 : Fin.last (s + 1) = (Fin.last s).succ := Fin.ext rfl
          rw [h3]
    rw [← sub_le_iff_le_add', lqRandAccumCost_sub_gain_eq_inner_lqCostMatrix, hZ_exp,
      inner_pmfFinExpect_right]
    have hpair_exp : pmfFinExpect (lqRandTrajPMF mod μ w T) (fun τ ↦
        inner ℝ (lqCostMatrix mod γ) (trajZ T τ)) ≤
        pmfFinExpect (lqRandTrajPMF mod μ w T) (fun τ ↦
          lqBellmanDistVal Q (trajZ T τ) (τ (Fin.last T)).1
            (μ T (fun i ↦ (τ i).1) (fun k ↦ (τ k.castSucc).2))) := by
      rw [pmfFinExpect_def, pmfFinExpect_def]
      refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hle := le_csSup (bddAbove_lqBellmanDist_image hQ_comp (trajZ T τ) (τ (Fin.last T)).1
        (μ T (fun i ↦ (τ i).1) (fun k ↦ (τ k.castSucc).2)))
        ⟨lqModelBellmanPair mod γ, hM_sub mod hmod, rfl⟩
      simpa using hle
    exact (hpair_exp.trans (hval_budget T)).trans (lqEpsBudget_le hε (T + 1))
  · exact ⟨fun _ _ _ ↦ pmfFinPure 0, fun mod hmod ↦ absurd ⟨mod, hmod⟩ hM_ne⟩

end RandomizedLQSufficiency

/-! ### Bridges with `lqBellmanStep`/`lqBellmanRHS` and separation counterexample -/

section BellmanDistBridges

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma ereal_le_of_forall_pos_add {a : EReal} {b : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → a ≤ ((b + δ : ℝ) : EReal)) : a ≤ (b : EReal) := by
  induction a using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (top_le_iff.mp (h 1 one_pos)) (EReal.coe_ne_top _)
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra! hgt
    have hδ := EReal.coe_le_coe_iff.mp (h ((r - b) / 2) (by linarith))
    linarith

/-- **Pointwise Bellman bound from the distribution-lifted hypothesis**: for any nonempty compact
`Q : Set (LQBellmanPair n m)` satisfying the distribution-lifted hypothesis of
`lqBellman_rand_sufficiency`, `lqBellmanStep Q Z x u ≤ (lqBellmanVal Q Z x u : EReal)` holds
everywhere. -/
theorem lqBellmanStep_le_of_distStep {Q : Set (LQBellmanPair n m)}
    (_hQ_ne : Q.Nonempty) (_hQ_comp : IsCompact Q)
    (hBellmanStepDist : ∀ Z x (ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite })
      (ζ : EuclideanSpace ℝ m → EuclideanSpace ℝ n) (δ : ℝ), 0 < δ →
      ∃ κ : EuclideanSpace ℝ m → { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        pmfFinExpect ν (fun u ↦
          lqBellmanDistVal Q
            (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u)))
            (ζ u) (κ u)) ≤
        lqBellmanDistVal Q Z x ν + δ) :
    ∀ Z x u, lqBellmanStep Q Z x u ≤ (lqBellmanVal Q Z x u : EReal) := by
  intro Z x u
  rw [lqBellmanStep_apply]
  refine iSup_le fun ζ ↦ ereal_le_of_forall_pos_add fun δ hδ ↦ ?_
  obtain ⟨κ, hκ⟩ := hBellmanStepDist Z x (pmfFinPure u) (fun _ ↦ ζ) δ hδ
  rw [pmfFinExpect_pmfFinPure, lqBellmanDistVal_pmfFinPure] at hκ
  exact (iInf_le _ (κ u)).trans (EReal.coe_le_coe_iff.mpr hκ)

/-- **Sion dual Bellman bound from the distribution-lifted hypothesis**: for any nonempty,
compact, convex `Q : Set (LQBellmanPair n m)` satisfying the distribution-lifted hypothesis of
`lqBellman_rand_sufficiency`, `lqBellmanRHS Q Z x u ≤ (lqBellmanVal Q Z x u : EReal)` holds
everywhere. -/
theorem lqBellmanRHS_le_of_distStep {Q : Set (LQBellmanPair n m)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hBellmanStepDist : ∀ Z x (ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite })
      (ζ : EuclideanSpace ℝ m → EuclideanSpace ℝ n) (δ : ℝ), 0 < δ →
      ∃ κ : EuclideanSpace ℝ m → { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        pmfFinExpect ν (fun u ↦
          lqBellmanDistVal Q
            (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u)))
            (ζ u) (κ u)) ≤
        lqBellmanDistVal Q Z x ν + δ) :
    ∀ Z x u, lqBellmanRHS Q Z x u ≤ (lqBellmanVal Q Z x u : EReal) := by
  intro Z x u
  rw [← lqBellmanStep_eq_lqBellmanRHS hQ_ne hQ_comp hQ_conv]
  exact lqBellmanStep_le_of_distStep hQ_ne hQ_comp hBellmanStepDist Z x u

/-- **Singleton equivalence**: for any singleton `Q = {p}`, the pointwise Bellman inequality
`lqBellmanRHS {p} Z x u ≤ (lqBellmanVal {p} Z x u : EReal)` implies the full distribution-lifted
step hypothesis of `lqBellman_rand_sufficiency`. -/
theorem distStep_of_singleton {p : LQBellmanPair n m}
    (hBellman : ∀ Z x u, lqBellmanRHS {p} Z x u ≤ (lqBellmanVal {p} Z x u : EReal)) :
    ∀ Z x (ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite })
      (ζ : EuclideanSpace ℝ m → EuclideanSpace ℝ n) (δ : ℝ), 0 < δ →
      ∃ κ : EuclideanSpace ℝ m → { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        pmfFinExpect ν (fun u ↦
          lqBellmanDistVal {p}
            (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u)))
            (ζ u) (κ u)) ≤
        lqBellmanDistVal {p} Z x ν + δ := by
  intro Z x ν ζ δ hδ
  have hval_eq : ∀ Z' x' u', lqBellmanVal {p} Z' x' u' =
      inner ℝ p.fst Z' +
        inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x' u')) := fun Z' x' u' ↦ by
    rw [lqBellmanVal_apply, Set.image_singleton, csSup_singleton]
  have hdist_eq : lqBellmanDistVal {p} Z x ν =
      pmfFinExpect ν (fun u ↦ lqBellmanVal {p} Z x u) := by
    rw [lqBellmanDistVal_apply, Set.image_singleton, csSup_singleton]
    simp_rw [hval_eq, pmfFinExpect_add, pmfFinExpect_const]
  have hex : ∀ u : EuclideanSpace ℝ m,
      ∃ ν' : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        lqBellmanDistVal {p}
          (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u))) (ζ u) ν' ≤
          lqBellmanVal {p} Z x u + δ := by
    intro u
    have hstep := hBellman Z x u
    rw [← lqBellmanStep_eq_lqBellmanRHS (Set.singleton_nonempty p) isCompact_singleton
      (convex_singleton p), lqBellmanStep_apply] at hstep
    have hinf_lt : (⨅ ν' : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        (lqBellmanDistVal {p}
          (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u)))
          (ζ u) ν' : EReal)) <
        ((lqBellmanVal {p} Z x u + δ : ℝ) : EReal) :=
      ((le_iSup_of_le (ζ u) le_rfl).trans hstep).trans_lt
        (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ))
    rw [iInf_lt_iff] at hinf_lt
    obtain ⟨ν', hν'⟩ := hinf_lt
    exact ⟨ν', (EReal.coe_lt_coe_iff.mp hν').le⟩
  refine ⟨fun u ↦ (hex u).choose, ?_⟩
  have hle_exp : pmfFinExpect ν (fun u ↦
      lqBellmanDistVal {p}
        (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u)))
        (ζ u) (hex u).choose) ≤
      pmfFinExpect ν (fun u ↦ lqBellmanVal {p} Z x u + δ) := by
    rw [pmfFinExpect_def, pmfFinExpect_def]
    exact Finset.sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_left (hex u).choose_spec ENNReal.toReal_nonneg
  rw [pmfFinExpect_add, pmfFinExpect_const, ← hdist_eq] at hle_exp
  exact hle_exp

end BellmanDistBridges

section BellmanDistCounterexample

private lemma inner_outerSelf_outerSelf_rand {p : Type*} [Fintype p]
    (v w : EuclideanSpace ℝ p) :
    inner ℝ (Matrix.SymmFrobenius.outerSelf v) (Matrix.SymmFrobenius.outerSelf w) =
      (inner ℝ v w) ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_left, PiLp.inner_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    RCLike.inner_apply, conj_trivial]
  calc ∑ i : p, v.ofLp i * ∑ j : p, w.ofLp i * w.ofLp j * v.ofLp j
    _ = ∑ i : p, (v.ofLp i * w.ofLp i) * ∑ j : p, v.ofLp j * w.ofLp j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : p, v.ofLp i * w.ofLp i) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ = (∑ i : p, w.ofLp i * v.ofLp i) ^ 2 := by simp_rw [mul_comm (v.ofLp _)]

private lemma pmfFinExpect_diracTwoPointPMF {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (μ δ : E) (f : E → F) :
    pmfFinExpect (diracTwoPointPMF μ δ) f = (1 / 2 : ℝ) • (f (μ + δ) + f (μ - δ)) := by
  rw [← integral_toProbMeasure, toProbMeasure_diracTwoPointPMF, integral_diracTwoPoint]

/-- **Separation counterexample (`Fin 1`)**: there exist `p₁, p₂ : LQBellmanPair (Fin 1) (Fin 1)`
such that `Q := convexHull ℝ {p₁, p₂}` is nonempty, compact, and convex and satisfies both
`lqBellmanStep Q Z x u ≤ (lqBellmanVal Q Z x u : EReal)` and
`lqBellmanRHS Q Z x u ≤ (lqBellmanVal Q Z x u : EReal)` everywhere, yet violates the
distribution-lifted step hypothesis at `Z = 0`, `x = !₂[1]`, `ν = diracTwoPointPMF 0 !₂[1]`,
`ζ = 0`, `δ = 1 / 2` (`lqBellmanDistVal Q 0 !₂[1] ν = 2` while every selector `κ` gives
expected next-step value `≥ 4 > 2 + 1 / 2`). -/
theorem counterexample_bellmanQ_not_distStep :
    let e₁ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      sumPairLp (!₂[1] : EuclideanSpace ℝ (Fin 1)) (!₂[1] : EuclideanSpace ℝ (Fin 1))
    let e₂ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      sumPairLp (!₂[1] : EuclideanSpace ℝ (Fin 1)) (!₂[-1] : EuclideanSpace ℝ (Fin 1))
    let Q₁ : Matrix.SymmFrobenius (Fin 1 ⊕ Fin 1) := Matrix.SymmFrobenius.outerSelf e₁
    let Q₂ : Matrix.SymmFrobenius (Fin 1 ⊕ Fin 1) := Matrix.SymmFrobenius.outerSelf e₂
    let f₀ : EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) :=
      sumTripleLp (0 : EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin 1)) !₂[1]
    let f₁ : EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) :=
      sumTripleLp (!₂[1] : EuclideanSpace ℝ (Fin 1)) (!₂[1] : EuclideanSpace ℝ (Fin 1)) 0
    let f₂ : EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) :=
      sumTripleLp (!₂[1] : EuclideanSpace ℝ (Fin 1)) (!₂[-1] : EuclideanSpace ℝ (Fin 1)) 0
    let S₁ : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) :=
      Matrix.SymmFrobenius.outerSelf f₁ - Matrix.SymmFrobenius.outerSelf f₀
    let S₂ : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) :=
      Matrix.SymmFrobenius.outerSelf f₂ - Matrix.SymmFrobenius.outerSelf f₀
    let p₁ : LQBellmanPair (Fin 1) (Fin 1) := WithLp.toLp 2 (S₁, Q₁)
    let p₂ : LQBellmanPair (Fin 1) (Fin 1) := WithLp.toLp 2 (S₂, Q₂)
    let Q : Set (LQBellmanPair (Fin 1) (Fin 1)) := convexHull ℝ ({p₁, p₂} : Set _)
    Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧
      (∀ Z x u, lqBellmanStep Q Z x u ≤ (lqBellmanVal Q Z x u : EReal)) ∧
      (∀ Z x u, lqBellmanRHS Q Z x u ≤ (lqBellmanVal Q Z x u : EReal)) ∧
      (let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
       let ν₀ : { r : PMF (EuclideanSpace ℝ (Fin 1)) // r.support.Finite } :=
         diracTwoPointPMF 0 !₂[1]
       lqBellmanDistVal Q 0 x₀ ν₀ = 2 ∧
         (∀ κ : EuclideanSpace ℝ (Fin 1) →
             { r : PMF (EuclideanSpace ℝ (Fin 1)) // r.support.Finite },
           (4 : ℝ) ≤ pmfFinExpect ν₀ (fun u ↦
             lqBellmanDistVal Q
               (Matrix.SymmFrobenius.outerSelf (sumTripleLp x₀ u 0)) 0 (κ u))) ∧
         ¬ (∀ Z x (ν : { r : PMF (EuclideanSpace ℝ (Fin 1)) // r.support.Finite })
             (ζ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (δ : ℝ), 0 < δ →
             ∃ κ : EuclideanSpace ℝ (Fin 1) →
               { r : PMF (EuclideanSpace ℝ (Fin 1)) // r.support.Finite },
               pmfFinExpect ν (fun u ↦
                 lqBellmanDistVal Q
                   (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u (ζ u)))
                   (ζ u) (κ u)) ≤
                 lqBellmanDistVal Q Z x ν + δ)) := by
  intro e₁ e₂ Q₁ Q₂ f₀ f₁ f₂ S₁ S₂ p₁ p₂ Q
  have hQ_ne : Q.Nonempty := (Set.insert_nonempty p₁ {p₂}).convexHull
  have hQ_comp : IsCompact Q :=
    Set.Finite.isCompact_convexHull ℝ ((Set.finite_singleton p₂).insert p₁)
  have hQ_conv : Convex ℝ Q := convex_convexHull ℝ _
  have hQ1 : ∀ x u : EuclideanSpace ℝ (Fin 1),
      inner ℝ Q₁ (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
        (x.ofLp 0 + u.ofLp 0) ^ 2 := fun x u ↦ by
    rw [show Q₁ = Matrix.SymmFrobenius.outerSelf e₁ from rfl, inner_outerSelf_outerSelf_rand]
    simp [e₁, PiLp.inner_apply]
  have hQ2 : ∀ x u : EuclideanSpace ℝ (Fin 1),
      inner ℝ Q₂ (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
        (x.ofLp 0 - u.ofLp 0) ^ 2 := fun x u ↦ by
    rw [show Q₂ = Matrix.SymmFrobenius.outerSelf e₂ from rfl, inner_outerSelf_outerSelf_rand]
    simp [e₂, PiLp.inner_apply]
    ring
  have hS1 : ∀ x u ζ : EuclideanSpace ℝ (Fin 1),
      inner ℝ S₁ (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) =
        (x.ofLp 0 + u.ofLp 0) ^ 2 - ζ.ofLp 0 ^ 2 := fun x u ζ ↦ by
    change inner ℝ (Matrix.SymmFrobenius.outerSelf f₁ - Matrix.SymmFrobenius.outerSelf f₀)
      (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) = _
    rw [inner_sub_left, inner_outerSelf_outerSelf_rand, inner_outerSelf_outerSelf_rand]
    simp [f₁, f₀, PiLp.inner_apply]
  have hS2 : ∀ x u ζ : EuclideanSpace ℝ (Fin 1),
      inner ℝ S₂ (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) =
        (x.ofLp 0 - u.ofLp 0) ^ 2 - ζ.ofLp 0 ^ 2 := fun x u ζ ↦ by
    change inner ℝ (Matrix.SymmFrobenius.outerSelf f₂ - Matrix.SymmFrobenius.outerSelf f₀)
      (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) = _
    rw [inner_sub_left, inner_outerSelf_outerSelf_rand, inner_outerSelf_outerSelf_rand]
    simp [f₂, f₀, PiLp.inner_apply]
    ring
  have hshift_all : ∀ (x u ζ : EuclideanSpace ℝ (Fin 1)) (p : LQBellmanPair (Fin 1) (Fin 1)),
      p ∈ Q →
        inner ℝ p.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
          inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) =
        inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
    intro x u ζ p hp
    have hsub : p ∈ {q : LQBellmanPair (Fin 1) (Fin 1) |
        inner ℝ q.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
          inner ℝ q.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) =
        inner ℝ q.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))} := by
      refine convexHull_min (s := {p₁, p₂}) ?_ ?_ hp
      · rintro q (rfl | rfl)
        · simp only [Set.mem_ofPred_eq, p₁, WithLp.toLp_fst, WithLp.toLp_snd, hS1, hQ1,
            WithLp.ofLp_zero, Pi.zero_apply, add_zero]
          ring
        · simp only [Set.mem_ofPred_eq, p₂, WithLp.toLp_fst, WithLp.toLp_snd, hS2, hQ2,
            WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
          ring
      · intro a ha b hb s t _ _ _
        simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
          WithLp.smul_snd, inner_add_left, inner_smul_left, RCLike.conj_to_real] at ha hb ⊢
        calc (s * inner ℝ a.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
                t * inner ℝ b.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ))) +
              (s * inner ℝ a.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) +
                t * inner ℝ b.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)))
          _ = s * (inner ℝ a.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
                  inner ℝ a.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0))) +
                t * (inner ℝ b.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
                  inner ℝ b.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0))) := by ring
          _ = s * inner ℝ a.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) +
                t * inner ℝ b.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
              rw [ha, hb]
    exact hsub
  have hpure_eq : ∀ Z x u ζ,
      lqBellmanDistVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) ζ
        (pmfFinPure 0) = lqBellmanVal Q Z x u := by
    intro Z x u ζ
    rw [lqBellmanDistVal_apply, lqBellmanVal_apply]
    congr 1
    ext r
    simp only [Set.mem_image, pmfFinExpect_pmfFinPure]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, by rw [inner_add_right, add_assoc, hshift_all x u ζ p hp]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, by rw [inner_add_right, add_assoc, hshift_all x u ζ p hp]⟩
  have hStep : ∀ Z x u, lqBellmanStep Q Z x u ≤ (lqBellmanVal Q Z x u : EReal) := by
    intro Z x u
    rw [lqBellmanStep_apply]
    refine iSup_le fun ζ ↦ (iInf_le _ (pmfFinPure 0)).trans_eq ?_
    rw [hpure_eq Z x u ζ]
  have hRHS : ∀ Z x u, lqBellmanRHS Q Z x u ≤ (lqBellmanVal Q Z x u : EReal) := by
    intro Z x u
    rw [← lqBellmanStep_eq_lqBellmanRHS hQ_ne hQ_comp hQ_conv]
    exact hStep Z x u
  refine ⟨hQ_ne, hQ_comp, hQ_conv, hStep, hRHS, ?_⟩
  intro x₀ ν₀
  have hp1 : p₁ ∈ Q := subset_convexHull ℝ _ (Set.mem_insert p₁ {p₂})
  have hp2 : p₂ ∈ Q := subset_convexHull ℝ _ (Set.mem_insert_of_mem p₁ (Set.mem_singleton p₂))
  have h0p : (0 : EuclideanSpace ℝ (Fin 1)) + (!₂[1] : EuclideanSpace ℝ (Fin 1)) =
      (!₂[1] : EuclideanSpace ℝ (Fin 1)) := zero_add _
  have h0m : (0 : EuclideanSpace ℝ (Fin 1)) - (!₂[1] : EuclideanSpace ℝ (Fin 1)) =
      (!₂[-1] : EuclideanSpace ℝ (Fin 1)) := by
    ext i; fin_cases i; simp
  have hval_const : ∀ p ∈ Q,
      inner ℝ p.fst (0 : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1)) +
        pmfFinExpect ν₀ (fun u ↦
          inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x₀ u))) = 2 := by
    intro p hp
    have hm : ∀ q : LQBellmanPair (Fin 1) (Fin 1),
        inner ℝ q.fst (0 : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1)) +
          pmfFinExpect ν₀ (fun u ↦
            inner ℝ q.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x₀ u))) =
          inner ℝ q.snd (pmfFinExpect ν₀ (fun u ↦
            Matrix.SymmFrobenius.outerSelf (sumPairLp x₀ u))) := fun q ↦ by
      rw [inner_zero_right, zero_add, inner_pmfFinExpect_right]
    rw [hm p]
    have hsub : p ∈ {q : LQBellmanPair (Fin 1) (Fin 1) |
        inner ℝ q.snd (pmfFinExpect ν₀ (fun u ↦
          Matrix.SymmFrobenius.outerSelf (sumPairLp x₀ u))) = 2} := by
      refine convexHull_min (s := {p₁, p₂}) ?_ ?_ hp
      · rintro q (rfl | rfl)
        · rw [Set.mem_ofPred_eq, ← hm p₁, inner_zero_right, zero_add,
            show ν₀ = diracTwoPointPMF (0 : EuclideanSpace ℝ (Fin 1)) !₂[1] from rfl,
            pmfFinExpect_diracTwoPointPMF, h0p, h0m]
          simp only [p₁, WithLp.toLp_snd, hQ1, x₀, smul_eq_mul]
          norm_num
        · rw [Set.mem_ofPred_eq, ← hm p₂, inner_zero_right, zero_add,
            show ν₀ = diracTwoPointPMF (0 : EuclideanSpace ℝ (Fin 1)) !₂[1] from rfl,
            pmfFinExpect_diracTwoPointPMF, h0p, h0m]
          simp only [p₂, WithLp.toLp_snd, hQ2, x₀, smul_eq_mul]
          norm_num
      · intro a ha b hb s t _ _ hst
        simp only [Set.mem_ofPred_eq, WithLp.add_snd, WithLp.smul_snd, inner_add_left,
          inner_smul_left, RCLike.conj_to_real] at ha hb ⊢
        rw [ha, hb, ← add_mul, hst, one_mul]
    exact hsub
  have hdist_eq_two : lqBellmanDistVal Q 0 x₀ ν₀ = 2 := by
    rw [lqBellmanDistVal_apply]
    have himg : (fun p : LQBellmanPair (Fin 1) (Fin 1) ↦
        inner ℝ p.fst (0 : Matrix.SymmFrobenius ((Fin 1 ⊕ Fin 1) ⊕ Fin 1)) +
          pmfFinExpect ν₀ (fun u ↦
            inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x₀ u)))) '' Q = {2} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨p, hp, hr⟩ ↦ hr ▸ hval_const p hp,
        fun hr ↦ ⟨p₁, hp1, hr ▸ hval_const p₁ hp1⟩⟩
    rw [himg, csSup_singleton]
  have hge_four : ∀ κ : EuclideanSpace ℝ (Fin 1) →
      { r : PMF (EuclideanSpace ℝ (Fin 1)) // r.support.Finite },
      (4 : ℝ) ≤ pmfFinExpect ν₀ (fun u ↦
        lqBellmanDistVal Q
          (Matrix.SymmFrobenius.outerSelf (sumTripleLp x₀ u 0)) 0 (κ u)) := by
    intro κ
    have hu_pos : (4 : ℝ) ≤ lqBellmanDistVal Q
        (Matrix.SymmFrobenius.outerSelf (sumTripleLp x₀ (!₂[1] : EuclideanSpace ℝ (Fin 1)) 0))
        0 (κ (!₂[1] : EuclideanSpace ℝ (Fin 1))) := by
      have hsup := le_csSup (bddAbove_lqBellmanDist_image hQ_comp
        (Matrix.SymmFrobenius.outerSelf (sumTripleLp x₀ (!₂[1] : EuclideanSpace ℝ (Fin 1)) 0))
        0 (κ (!₂[1] : EuclideanSpace ℝ (Fin 1)))) ⟨p₁, hp1, rfl⟩
      rw [← lqBellmanDistVal_apply] at hsup
      have hS_eval : inner ℝ p₁.fst
          (Matrix.SymmFrobenius.outerSelf
            (sumTripleLp x₀ (!₂[1] : EuclideanSpace ℝ (Fin 1)) 0)) = 4 := by
        simp only [p₁, WithLp.toLp_fst, hS1, x₀]
        norm_num
      have hexp_nonneg : 0 ≤ pmfFinExpect (κ (!₂[1] : EuclideanSpace ℝ (Fin 1))) (fun v ↦
          inner ℝ p₁.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 v))) := by
        rw [pmfFinExpect_def]
        refine Finset.sum_nonneg fun v _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
        simp only [p₁, WithLp.toLp_snd, hQ1]
        exact sq_nonneg _
      linarith
    have hu_neg : (4 : ℝ) ≤ lqBellmanDistVal Q
        (Matrix.SymmFrobenius.outerSelf (sumTripleLp x₀ (!₂[-1] : EuclideanSpace ℝ (Fin 1)) 0))
        0 (κ (!₂[-1] : EuclideanSpace ℝ (Fin 1))) := by
      have hsup := le_csSup (bddAbove_lqBellmanDist_image hQ_comp
        (Matrix.SymmFrobenius.outerSelf (sumTripleLp x₀ (!₂[-1] : EuclideanSpace ℝ (Fin 1)) 0))
        0 (κ (!₂[-1] : EuclideanSpace ℝ (Fin 1)))) ⟨p₂, hp2, rfl⟩
      rw [← lqBellmanDistVal_apply] at hsup
      have hS_eval : inner ℝ p₂.fst
          (Matrix.SymmFrobenius.outerSelf
            (sumTripleLp x₀ (!₂[-1] : EuclideanSpace ℝ (Fin 1)) 0)) = 4 := by
        simp only [p₂, WithLp.toLp_fst, hS2, x₀]
        norm_num
      have hexp_nonneg : 0 ≤ pmfFinExpect (κ (!₂[-1] : EuclideanSpace ℝ (Fin 1))) (fun v ↦
          inner ℝ p₂.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 v))) := by
        rw [pmfFinExpect_def]
        refine Finset.sum_nonneg fun v _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
        simp only [p₂, WithLp.toLp_snd, hQ2]
        exact sq_nonneg _
      linarith
    rw [show ν₀ = diracTwoPointPMF (0 : EuclideanSpace ℝ (Fin 1)) !₂[1] from rfl,
      pmfFinExpect_diracTwoPointPMF, h0p, h0m, smul_eq_mul]
    linarith
  refine ⟨hdist_eq_two, hge_four, fun hdist ↦ ?_⟩
  obtain ⟨κ, hκ⟩ := hdist 0 x₀ ν₀ (fun _ ↦ 0) (1 / 2) (by norm_num)
  have h4 := hge_four κ
  simp only [zero_add] at hκ
  linarith [hdist_eq_two]

end BellmanDistCounterexample

end Papers.arxiv_2511_22758
