module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anders Rantzer, "Minimax Optimal Adaptive Control for Systems on Cones", arXiv:2511.22758,
https://arxiv.org/abs/2511.22758v1. Original paper copyright (c) 2025 Anders Rantzer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2511.22758/README.md. -/

public import Papers.arxiv_2511_22758.ExplicitExample

/-!
# Pure-State Section 6 Bellman Theorem, Closed-Loop Sign-Switching Law, and Counterexamples

This module formalizes the unconditional pure-state Section 6 Bellman theorem
(`\eqref{eqn:BellmanQ}` without extra exploration assumptions), sharp equality `=`, a closed-loop
causal randomized switching policy achieving the exact $\gamma_\alpha^2$ gain bound, a
non-degenerate `Fin 2` witness, and two sharp Section 6 boundary counterexamples for Anders
Rantzer, *Minimax Optimal Adaptive Control for Systems on Cones* (`arXiv:2511.22758`,
`25cdcArxiv.tex`).

## Main declarations

- `IsPureStateMAlphaModel`, `IsPureStateMAlphaModel.negInputModel`,
  `IsPureStateMAlphaModel.cost_nonneg`, `IsPureStateMAlphaModel.cost_le_norm_sq`,
  `IsPureStateMAlphaModel.norm_sq_mulVec_transpose`, `inner_eucMulVec_transpose`,
  `mem_explicitConeQ_sign_iff`.
- `explicitSignCone_bellmanStep_le`, `explicitSignCone_bellmanRHS_le`: unconditional Bellman
  inequality on `explicitConeQ (insert mod {negInputModel mod}) α` for any `IsPureStateMAlphaModel`.
- `explicitSignCone_bellmanStep_eq`, `explicitSignCone_bellmanRHS_eq`: sharp Bellman equality `=`
  when `⟪M, outerSelf (x, 0)⟫ = ‖x‖^2` and `‖Ax‖ = α ‖x‖`.
- `pureStateDiff`, `pureStateSignLaw`, `pureStatePotential`, `pureStateSignLaw_gainBound`:
  explicit closed-loop causal randomized control law achieving the $\gamma_\alpha^2$ gain bound
  simultaneously for `mod` and `negInputModel mod`.
- `witnessPureStateModelFin2`, `witnessPureStateSection6_exists`: concrete `Fin 2` witness
  verifying all hypotheses, sharp Bellman equality, and closed-loop gain bounds.
- `counterexample_section6_unbounded_input_cost`, `counterexample_section6_two_state_matrices`:
  counterexamples showing necessity of pure-state cost and sign-only model variation.

## Source correspondence

- Section 6 (`25cdcArxiv.tex`, `lines 311–339`): `IsPureStateMAlphaModel`,
  `explicitSignCone_bellmanStep_le`, `explicitSignCone_bellmanStep_eq`, `pureStateSignLaw`,
  `pureStateSignLaw_gainBound`.
-/

public section

namespace Papers.arxiv_2511_22758

open Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal

/-! ### Pure-state Section 6 model class and 5-generator convex hull -/

section PureStateModel

/-- Pure-state Section 6 model class: `mod ∈ ℳ_α`, `M ⪰ 0` is state-only (`|(x, u)|_M^2 =
|(x, 0)|_M^2`), and `B Bᵀ = I` (together with `Bᵀ B = I` from `IsMAlphaModel`). -/
@[expose] def IsPureStateMAlphaModel {n m : Type*} [Fintype n] [Fintype m]
    (α : ℝ) (mod : LQModel n m) : Prop :=
  IsMAlphaModel α mod ∧
    mod.M ∈ ProperCone.psdCone (n ⊕ m) ∧
    (∀ (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m),
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
        inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x 0))) ∧
    (∀ y : EuclideanSpace ℝ n, eucMulVec mod.B (eucMulVec mod.Bᵀ y) = y)

/-- Definitional equality for `IsPureStateMAlphaModel`. -/
lemma isPureStateMAlphaModel_def {n m : Type*} [Fintype n] [Fintype m]
    (α : ℝ) (mod : LQModel n m) :
    IsPureStateMAlphaModel α mod =
      (IsMAlphaModel α mod ∧
        mod.M ∈ ProperCone.psdCone (n ⊕ m) ∧
        (∀ (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m),
          inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
            inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x 0))) ∧
        (∀ y : EuclideanSpace ℝ n, eucMulVec mod.B (eucMulVec mod.Bᵀ y) = y)) := rfl

/-- Characterization of `IsPureStateMAlphaModel`. -/
lemma isPureStateMAlphaModel_iff {n m : Type*} [Fintype n] [Fintype m]
    {α : ℝ} {mod : LQModel n m} :
    IsPureStateMAlphaModel α mod ↔
      IsMAlphaModel α mod ∧
        mod.M ∈ ProperCone.psdCone (n ⊕ m) ∧
        (∀ (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m),
          inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
            inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x 0))) ∧
        (∀ y : EuclideanSpace ℝ n, eucMulVec mod.B (eucMulVec mod.Bᵀ y) = y) := .rfl

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Adjoint identity `⟪u, Bᵀ y⟫ = ⟪B u, y⟫` for `eucMulVec`. -/
theorem inner_eucMulVec_transpose (B : Matrix n m ℝ) (u : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ n) :
    inner ℝ u (eucMulVec Bᵀ y) = inner ℝ (eucMulVec B u) y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, eucMulVec_def, eucMulVec_def, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec]

/-- Sign-flip invariance of `IsPureStateMAlphaModel` under `B ↦ -B`. -/
theorem IsPureStateMAlphaModel.negInputModel {α : ℝ} {mod : LQModel n m}
    (hmod : IsPureStateMAlphaModel α mod) :
    IsPureStateMAlphaModel α (negInputModel mod) := by
  refine ⟨isMAlphaModel_negInputModel_of_even hmod.1
    (fun x u ↦ by rw [hmod.2.2.1 x (-u), hmod.2.2.1 x u]), hmod.2.1, hmod.2.2.1, fun y ↦ ?_⟩
  have hBt : eucMulVec (-mod.B)ᵀ y = -eucMulVec mod.Bᵀ y := by
    ext j; simp [eucMulVec_apply, Matrix.transpose_neg, Matrix.neg_mulVec]
  have hB : ∀ v, eucMulVec (-mod.B) v = -eucMulVec mod.B v := fun v ↦ by
    ext i; simp [eucMulVec_apply, Matrix.neg_mulVec]
  rw [negInputModel_def, hBt, hB, eucMulVec_neg, neg_neg, hmod.2.2.2 y]

/-- Stage cost of `IsPureStateMAlphaModel` is nonnegative. -/
theorem IsPureStateMAlphaModel.cost_nonneg {α : ℝ} {mod : LQModel n m}
    (hmod : IsPureStateMAlphaModel α mod) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    0 ≤ inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) :=
  ProperCone.inner_nonneg_of_mem_psdCone hmod.2.1 (ProperCone.outerSelf_mem_psdCone _)

/-- Stage cost of `IsPureStateMAlphaModel` is bounded above by `‖x‖ ^ 2`. -/
theorem IsPureStateMAlphaModel.cost_le_norm_sq {α : ℝ} {mod : LQModel n m}
    (hmod : IsPureStateMAlphaModel α mod) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤ ‖x‖ ^ 2 := by
  obtain ⟨u₀, hu₀⟩ := hmod.1.2.2 x
  have hspec := hu₀ (eucMulVec mod.A x + eucMulVec mod.B u₀)
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hspec
  rw [hmod.2.2.1 x u, ← hmod.2.2.1 x u₀]
  linarith [sq_nonneg ‖eucMulVec mod.A x + eucMulVec mod.B u₀‖]

/-- Transpose isometry `‖Bᵀ y‖ ^ 2 = ‖y‖ ^ 2` for `IsPureStateMAlphaModel`. -/
theorem IsPureStateMAlphaModel.norm_sq_mulVec_transpose {α : ℝ} {mod : LQModel n m}
    (hmod : IsPureStateMAlphaModel α mod) (y : EuclideanSpace ℝ n) :
    ‖eucMulVec mod.Bᵀ y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← hmod.1.2.1 (eucMulVec mod.Bᵀ y), hmod.2.2.2 y]

/-- Positive semidefiniteness of `explicitQMinus mod α` for `α > 0` and `mod.M ∈ psdCone`. -/
theorem explicitQMinus_mem_psdCone {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hM : mod.M ∈ ProperCone.psdCone (n ⊕ m)) :
    explicitQMinus mod α ∈ ProperCone.psdCone (n ⊕ m) :=
  explicitQPlus_mem_psdCone hα hM

private lemma explicitSPlus_eq (mod : LQModel n m) (α : ℝ) :
    explicitSPlus mod α = lqCostMatrix mod (gammaAlpha α) := rfl

private lemma explicitQMinus_eq (mod : LQModel n m) (α : ℝ) :
    explicitQMinus mod α = explicitQPlus (negInputModel mod) α := rfl

private lemma negInputModel_negInputModel (mod : LQModel n m) :
    negInputModel (negInputModel mod) = mod := by
  cases mod; simp [negInputModel]

private lemma explicitSZero_negInputModel (mod : LQModel n m) (α : ℝ) :
    explicitSZero (negInputModel mod) α = explicitSZero mod α := by
  have hS0 (m' : LQModel n m) :
      explicitSZero m' α = (1 / 2 : ℝ) • (explicitSPlus m' α + explicitSMinus m' α) := rfl
  have h1 : explicitSPlus (negInputModel mod) α = explicitSMinus mod α :=
    (explicitSMinus_eq_explicitSPlus_negInputModel mod α).symm
  have h2 : explicitSMinus (negInputModel mod) α = explicitSPlus mod α := by
    rw [explicitSMinus_eq_explicitSPlus_negInputModel, negInputModel_negInputModel]
  rw [hS0, hS0, h1, h2, add_comm]

private lemma mem_explicitConeQ_of_gen {F : Finset (LQModel n m)} {mod : LQModel n m}
    (hmod : mod ∈ F) {α : ℝ} {p : LQBellmanPair n m}
    (hp : p = lqModelBellmanPair mod (gammaAlpha α) ∨
      p = WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α) ∨
      p = WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α) ∨
      p = WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α)) :
    p ∈ explicitConeQ F α :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_explicitGenerators_iff.mpr ⟨mod, hmod, hp⟩))

private lemma sum_five_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {g₁ g₂ g₃ g₄ g₅ : E}
    (hg₁ : g₁ ∈ C) (hg₂ : g₂ ∈ C) (hg₃ : g₃ ∈ C) (hg₄ : g₄ ∈ C) (hg₅ : g₅ ∈ C)
    {a₁ a₂ a₃ a₄ a₅ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (ha₄ : 0 ≤ a₄) (ha₅ : 0 ≤ a₅) (hsum : a₁ + a₂ + a₃ + a₄ + a₅ = 1) :
    a₁ • g₁ + a₂ • g₂ + a₃ • g₃ + a₄ • g₄ + a₅ • g₅ ∈ C := by
  let w : Fin 5 → ℝ := ![a₁, a₂, a₃, a₄, a₅]; let z : Fin 5 → E := ![g₁, g₂, g₃, g₄, g₅]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ w i :=
    fun i _ ↦ by fin_cases i <;> assumption
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 5)), z i ∈ C :=
    fun i _ ↦ by fin_cases i <;> assumption
  simpa [w, z, Fin.sum_univ_succ, add_assoc] using
    hC.sum_mem hw0 (by simp [w, Fin.sum_univ_succ]; linarith) hz

/-- **Explicit 5-generator convex hull characterization**: for
`F := insert mod {negInputModel mod}`, every `p ∈ explicitConeQ F α` is a convex combination of
`(S_+, Q_+)`, `(S_-, Q_-)`, `(S_0, Q_0)`, `(S_+, 0)`, and `(S_-, 0)`. -/
theorem mem_explicitConeQ_sign_iff [DecidableEq (LQModel n m)] (mod : LQModel n m) (α : ℝ)
    (p : LQBellmanPair n m) :
    p ∈ explicitConeQ (insert mod {negInputModel mod}) α ↔
      ∃ aPlus aMinus aZero bPlus bMinus : ℝ,
        0 ≤ aPlus ∧ 0 ≤ aMinus ∧ 0 ≤ aZero ∧ 0 ≤ bPlus ∧ 0 ≤ bMinus ∧
        aPlus + aMinus + aZero + bPlus + bMinus = 1 ∧
        p = aPlus • WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α) +
            aMinus • WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α) +
            aZero • WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α) +
            bPlus • WithLp.toLp 2 (explicitSPlus mod α, 0) +
            bMinus • WithLp.toLp 2 (explicitSMinus mod α, 0) := by
  let F : Finset (LQModel n m) := insert mod {negInputModel mod}
  let gP : LQBellmanPair n m := WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α)
  let gM : LQBellmanPair n m := WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α)
  let gZ : LQBellmanPair n m := WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α)
  let gP0 : LQBellmanPair n m := WithLp.toLp 2 (explicitSPlus mod α, 0)
  let gM0 : LQBellmanPair n m := WithLp.toLp 2 (explicitSMinus mod α, 0)
  have hP0_eq : lqModelBellmanPair mod (gammaAlpha α) = gP0 := by
    rw [lqModelBellmanPair_def, ← explicitSPlus_eq]
  have hM0_eq : lqModelBellmanPair (negInputModel mod) (gammaAlpha α) = gM0 := by
    rw [lqModelBellmanPair_def, ← explicitSPlus_eq, ← explicitSMinus_eq_explicitSPlus_negInputModel]
  constructor
  · intro hp
    have hp' : p ∈ convexHull ℝ (explicitGenerators F α : Set (LQBellmanPair n m)) := hp
    refine convexHull_min (t := {q | ∃ aPlus aMinus aZero bPlus bMinus : ℝ,
        0 ≤ aPlus ∧ 0 ≤ aMinus ∧ 0 ≤ aZero ∧ 0 ≤ bPlus ∧ 0 ≤ bMinus ∧
        aPlus + aMinus + aZero + bPlus + bMinus = 1 ∧
        q = aPlus • gP + aMinus • gM + aZero • gZ + bPlus • gP0 + bMinus • gM0}) ?_ ?_ hp'
    · intro g hg; rw [Finset.mem_coe, mem_explicitGenerators_iff] at hg
      obtain ⟨mod', hmod', hg'⟩ := hg
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmod'
      rcases hmod' with rfl | rfl <;> rcases hg' with rfl | rfl | rfl | rfl <;>
        [ refine ⟨0, 0, 0, 1, 0, ?_⟩; refine ⟨1, 0, 0, 0, 0, ?_⟩; refine ⟨0, 1, 0, 0, 0, ?_⟩;
          refine ⟨0, 0, 1, 0, 0, ?_⟩; refine ⟨0, 0, 0, 0, 1, ?_⟩; refine ⟨0, 1, 0, 0, 0, ?_⟩;
          refine ⟨1, 0, 0, 0, 0, ?_⟩; refine ⟨0, 0, 1, 0, 0, ?_⟩ ] <;>
        (try rw [hP0_eq]) <;> (try rw [hM0_eq]) <;>
        (try rw [← explicitSMinus_eq_explicitSPlus_negInputModel, ← explicitQMinus_eq]) <;>
        (try rw [explicitSMinus_eq_explicitSPlus_negInputModel, explicitQMinus_eq,
          negInputModel_negInputModel]) <;>
        (try rw [explicitSZero_negInputModel, explicitQZero_negInputModel]) <;>
        simp [gP, gM, gZ, gP0, gM0]
    · rintro q₁ ⟨a₁, b₁, c₁, d₁, e₁, ha₁, hb₁, hc₁, hd₁, he₁, hs₁, rfl⟩
        q₂ ⟨a₂, b₂, c₂, d₂, e₂, ha₂, hb₂, hc₂, hd₂, he₂, hs₂, rfl⟩ s t hs ht hst
      refine ⟨s * a₁ + t * a₂, s * b₁ + t * b₂, s * c₁ + t * c₂, s * d₁ + t * d₂,
        s * e₁ + t * e₂, by positivity, by positivity, by positivity, by positivity, by positivity,
        by linear_combination s * hs₁ + t * hs₂ + hst, by module⟩
  · rintro ⟨aPlus, aMinus, aZero, bPlus, bMinus, haP, haM, haZ, hbP, hbM, hsum, rfl⟩
    have hmF : mod ∈ F := Finset.mem_insert_self mod _
    exact sum_five_mem_convex (convex_explicitConeQ F α)
      (mem_explicitConeQ_of_gen hmF (α := α) (Or.inr (Or.inl rfl)))
      (mem_explicitConeQ_of_gen hmF (α := α) (Or.inr (Or.inr (Or.inl rfl))))
      (mem_explicitConeQ_of_gen hmF (α := α) (Or.inr (Or.inr (Or.inr rfl))))
      (mem_explicitConeQ_of_gen hmF (α := α) (p := gP0) (Or.inl hP0_eq.symm))
      (mem_explicitConeQ_of_gen (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (α := α)
        (p := gM0) (Or.inl hM0_eq.symm))
      haP haM haZ hbP hbM hsum

end PureStateModel

/-! ### Unconditional Bellman inequality for pure-state Section 6 models -/

section PureStateBellmanInequality

private lemma two_mul_inv_mul_sq_eq {α : ℝ} (hα : 0 < α) :
    2 * (1 / (1 - 1 / (gammaAlpha α) ^ 2)) * α ^ 2 = ((gammaAlpha α) ^ 2 - 1) / 2 := by
  have hγ : 1 < gammaAlpha α := one_lt_gammaAlpha hα
  have hγ0 : gammaAlpha α ≠ 0 := by linarith
  have hsq := gammaAlpha_sq_sub_one α
  rw [one_sub_inv_gammaAlpha_sq hα]; field_simp [hγ0, hα.ne']; nlinarith

private lemma four_mul_sq_div_eq {α : ℝ} (hα : 0 < α) :
    4 * α ^ 2 / (1 - 1 / (gammaAlpha α) ^ 2) = (gammaAlpha α) ^ 2 - 1 := by
  rw [show 4 * α ^ 2 / (1 - 1 / (gammaAlpha α) ^ 2) =
    2 * (2 * (1 / (1 - 1 / (gammaAlpha α) ^ 2)) * α ^ 2) by ring, two_mul_inv_mul_sq_eq hα]; ring

private lemma quad_sup_zeta_half_eq {n : Type*} [Fintype n] {γ : ℝ} (hγ : 1 < γ)
    (y ζ : EuclideanSpace ℝ n) :
    -γ ^ 2 * ‖y - ζ‖ ^ 2 + ((γ ^ 2 + 1) / 2) * ‖ζ‖ ^ 2 =
      -((γ ^ 2 - 1) / 2) * ‖ζ - (2 * γ ^ 2 / (γ ^ 2 - 1)) • y‖ ^ 2 +
        ((γ ^ 2 + 1) / (1 - 1 / γ ^ 2)) * ‖y‖ ^ 2 := by
  have hγ0 : γ ≠ 0 := by linarith
  have hden : γ ^ 2 - 1 ≠ 0 := by nlinarith
  set c : ℝ := 2 * γ ^ 2 / (γ ^ 2 - 1)
  have hinner : inner ℝ ζ (c • y) = c * inner ℝ y ζ := by rw [inner_smul_right, real_inner_comm]
  rw [norm_sub_sq_real y ζ, norm_sub_sq_real ζ (c • y), hinner, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hc1 : -((γ ^ 2 - 1) / 2) * c = -γ ^ 2 := by simp only [c]; field_simp [hden]
  have hc2 : -((γ ^ 2 - 1) / 2) * c ^ 2 + ((γ ^ 2 + 1) / (1 - 1 / γ ^ 2)) = -γ ^ 2 := by
    simp only [c]; field_simp [hden, hγ0]; ring
  linear_combination (2 * inner ℝ y ζ) * hc1 - ‖y‖ ^ 2 * hc2

private lemma quad_sup_zeta_half_le {n : Type*} [Fintype n] {γ : ℝ} (hγ : 1 < γ)
    (y ζ : EuclideanSpace ℝ n) :
    -γ ^ 2 * ‖y - ζ‖ ^ 2 + ((γ ^ 2 + 1) / 2) * ‖ζ‖ ^ 2 ≤
      ((γ ^ 2 + 1) / (1 - 1 / γ ^ 2)) * ‖y‖ ^ 2 := by
  rw [quad_sup_zeta_half_eq hγ y ζ]
  linarith [mul_nonneg (show 0 ≤ (γ ^ 2 - 1) / 2 by nlinarith)
    (sq_nonneg ‖ζ - (2 * γ ^ 2 / (γ ^ 2 - 1)) • y‖)]

private lemma quad_sup_zeta_half_attained {n : Type*} [Fintype n] {γ : ℝ} (hγ : 1 < γ)
    (y : EuclideanSpace ℝ n) :
    -γ ^ 2 * ‖y - (2 * γ ^ 2 / (γ ^ 2 - 1)) • y‖ ^ 2 +
        ((γ ^ 2 + 1) / 2) * ‖(2 * γ ^ 2 / (γ ^ 2 - 1)) • y‖ ^ 2 =
      ((γ ^ 2 + 1) / (1 - 1 / γ ^ 2)) * ‖y‖ ^ 2 := by
  rw [quad_sup_zeta_half_eq hγ y ((2 * γ ^ 2 / (γ ^ 2 - 1)) • y)]; simp

private lemma exists_coe_lt_of_bot_lt {b : EReal} (hb : ⊥ < b) : ∃ B : ℝ, (B : EReal) < b := by
  cases b with
  | bot => exact absurd hb (lt_irrefl _)
  | top => exact ⟨0, EReal.coe_lt_top 0⟩
  | coe r => exact ⟨r - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma iInf_quad_eq_bot {m : Type*} (f : EuclideanSpace ℝ m → ℝ)
    (e : EuclideanSpace ℝ m) (c₀ c₁ c₂ : ℝ) (hc₂ : 0 < c₂)
    (hf : ∀ t : ℝ, f (t • e) = c₀ + t * c₁ - t ^ 2 * c₂) :
    (⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      ((pmfFinExpect ν f : ℝ) : EReal)) = ⊥ := by
  rw [iInf_eq_bot]; intro b hb; obtain ⟨B, hB⟩ := exists_coe_lt_of_bot_lt hb
  let t : ℝ := max 1 ((2 * |c₀| + 2 * |c₁| + 2 * |B| + 2) / c₂)
  refine ⟨pmfFinPure (t • e), lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ?_) hB⟩
  rw [pmfFinExpect_pmfFinPure, hf t]
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_mul : 2 * |c₀| + 2 * |c₁| + 2 * |B| + 2 ≤ t * c₂ :=
    (div_le_iff₀ hc₂).mp (le_max_right _ _)
  have h1 : 2 * |c₀| + 2 * |B| + 2 ≤ t * (2 * |c₀| + 2 * |B| + 2) :=
    le_mul_of_one_le_left (by positivity) ht1
  have ht_sq : 2 * |c₀| + 2 * |B| + 2 ≤ t ^ 2 * c₂ - t * (2 * |c₁|) := by
    nlinarith [mul_le_mul_of_nonneg_left ht_mul (by linarith : 0 ≤ t)]
  have hc1 : t * c₁ ≤ t * |c₁| := mul_le_mul_of_nonneg_left (le_abs_self c₁) (by linarith)
  linarith [le_abs_self c₀, neg_abs_le B, abs_nonneg c₀, abs_nonneg c₁, abs_nonneg B,
    mul_nonneg (by linarith : 0 ≤ t) (abs_nonneg c₁)]

private lemma iInf_linear_eq_bot {m : Type*} (f : EuclideanSpace ℝ m → ℝ)
    (e : EuclideanSpace ℝ m) (c₀ c₁ : ℝ) (hc₁ : 0 < c₁)
    (hf : ∀ t : ℝ, f (t • e) = c₀ - t * c₁) :
    (⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      ((pmfFinExpect ν f : ℝ) : EReal)) = ⊥ := by
  rw [iInf_eq_bot]; intro b hb; obtain ⟨B, hB⟩ := exists_coe_lt_of_bot_lt hb
  let t : ℝ := (|c₀| + |B| + 1) / c₁
  refine ⟨pmfFinPure (t • e), lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ?_) hB⟩
  rw [pmfFinExpect_pmfFinPure, hf t, div_mul_cancel₀ _ hc₁.ne']
  linarith [le_abs_self c₀, neg_abs_le B]

private lemma pmfFinExpect_real_le {α : Type*} (ν : { r : PMF α // r.support.Finite })
    {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : pmfFinExpect ν f ≤ pmfFinExpect ν g := by
  rw [pmfFinExpect_def, pmfFinExpect_def]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma inner_pureState_snd_combo {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod : IsPureStateMAlphaModel α mod)
    {lPlus lMinus lZero : ℝ} (hsum : lPlus + lMinus + lZero = 1)
    (ζ : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    let γ := gammaAlpha α
    let inv1 := 1 / (1 - 1 / γ ^ 2)
    let s := lZero * γ ^ 2
    let δ := lPlus - lMinus
    inner ℝ (lPlus • explicitQPlus mod α + lMinus • explicitQMinus mod α +
        lZero • explicitQZero mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) +
        inv1 * ((1 - s) * ‖v‖ ^ 2 +
          2 * δ * inner ℝ (eucMulVec mod.A ζ) (eucMulVec mod.B v) +
          (1 + s) * ‖eucMulVec mod.A ζ‖ ^ 2) := by
  set γ := gammaAlpha α; have hγ : 1 < γ := one_lt_gammaAlpha hα
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ ^ 2 - 1 ≠ 0 := by nlinarith
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_explicitQPlus_outerSelf,
    inner_explicitQMinus_outerSelf, inner_explicitQZero_outerSelf mod α hmod.1.2.1, hmod.2.2.1 ζ v]
  rw [norm_add_sq_real, norm_sub_sq_real, hmod.1.2.1 v]
  set inv1 := 1 / (1 - 1 / γ ^ 2); have hl : lPlus + lMinus = 1 - lZero := by linarith
  have hv_c : lPlus * inv1 + lMinus * inv1 - lZero * γ ^ 2 = inv1 * (1 - lZero * γ ^ 2) := by
    rw [show lPlus * inv1 + lMinus * inv1 = (1 - lZero) * inv1 by linear_combination inv1 * hl]
    simp only [inv1]; field_simp [hγ0, hγ1]; ring
  have hA_c : lPlus * inv1 + lMinus * inv1 + lZero * ((γ ^ 2 + 1) / (1 - 1 / γ ^ 2)) =
      inv1 * (1 + lZero * γ ^ 2) := by
    rw [show lPlus * inv1 + lMinus * inv1 = (1 - lZero) * inv1 by linear_combination inv1 * hl]
    simp only [inv1]; field_simp [hγ0, hγ1]; ring
  linear_combination (inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0))) * hsum +
    ‖v‖ ^ 2 * hv_c + ‖eucMulVec mod.A ζ‖ ^ 2 * hA_c

private lemma lqBellmanVal_signHat_ge [DecidableEq (LQModel n m)]
    {mod : LQModel n m} {α : ℝ} (hα : 0 < α) (hmod : IsPureStateMAlphaModel α mod)
    {lP lM lZ : ℝ} (hlP : 0 ≤ lP) (hlM : 0 ≤ lM) (hlZ : 0 ≤ lZ) (hl_sum : lP + lM + lZ = 1)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (ζ : EuclideanSpace ℝ n) :
    let F : Finset (LQModel n m) := insert mod {negInputModel mod}
    let γ := gammaAlpha α
    let d := |lP - lM|
    let pTilde : LQBellmanPair n m :=
      lP • WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α) +
      lM • WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α) +
      lZ • WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α)
    inner ℝ pTilde.fst Z +
        inner ℝ pTilde.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
        (d + (1 - d) * ((γ ^ 2 + 1) / 2)) * ‖ζ‖ ^ 2 ≤
      lqBellmanVal (explicitConeQ F α) Z x u := by
  dsimp only
  let F : Finset (LQModel n m) := insert mod {negInputModel mod}
  set γ := gammaAlpha α; set δ := lP - lM; set d := |δ|
  let gP : LQBellmanPair n m := WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α)
  let gM : LQBellmanPair n m := WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α)
  let gZ : LQBellmanPair n m := WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α)
  let pTilde : LQBellmanPair n m := lP • gP + lM • gM + lZ • gZ
  have hγ : 1 < γ := one_lt_gammaAlpha hα; have hd_nn : 0 ≤ d := abs_nonneg δ
  have hd_le1 : d ≤ 1 := by
    have ha := abs_sub lP lM; rw [abs_of_nonneg hlP, abs_of_nonneg hlM] at ha; linarith
  have hmF : mod ∈ F := Finset.mem_insert_self mod _
  have hZ_m := mem_explicitConeQ_of_gen hmF (α := α) (Or.inr (Or.inr (Or.inr rfl)))
  have hS0 : explicitSZero mod α = (1 / 2 : ℝ) • (explicitSPlus mod α + explicitSMinus mod α) := rfl
  have hP_fst : pTilde.fst =
      (lP + lZ * (1 / 2 : ℝ)) • explicitSPlus mod α +
        (lM + lZ * (1 / 2 : ℝ)) • explicitSMinus mod α := by
    simp only [pTilde, gP, gM, gZ, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst, hS0]; module
  have hzero_step : inner ℝ (explicitSZero mod α)
        (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) + ((γ ^ 2 + 1) / 2) * ‖ζ‖ ^ 2 ≤
      inner ℝ (explicitQZero mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
    rw [inner_explicitSZero_outerSelf mod α hmod.1.2.1,
      inner_explicitQZero_outerSelf mod α hmod.1.2.1]
    linarith [quad_sup_zeta_half_le hγ (eucMulVec mod.A x) ζ]
  have hplus_step : inner ℝ (explicitSPlus mod α)
        (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) + ‖ζ‖ ^ 2 ≤
      inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
    rw [inner_explicitSPlus_outerSelf, inner_explicitQPlus_outerSelf]
    linarith [quad_sup_zeta_le hγ (eucMulVec mod.A x + eucMulVec mod.B u) ζ]
  have hminus_step : inner ℝ (explicitSMinus mod α)
        (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) + ‖ζ‖ ^ 2 ≤
      inner ℝ (explicitQMinus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
    rw [inner_explicitSMinus_outerSelf, inner_explicitQMinus_outerSelf]
    linarith [quad_sup_zeta_le hγ (eucMulVec mod.A x - eucMulVec mod.B u) ζ]
  have hfinish : ∀ {gSign : LQBellmanPair n m} {s₁ s₂ : ℝ}, gSign ∈ explicitConeQ F α →
      ((1 - d) * (1 / 2 : ℝ) + s₁ * d = lP + lZ * (1 / 2 : ℝ)) →
      ((1 - d) * (1 / 2 : ℝ) + s₂ * d = lM + lZ * (1 / 2 : ℝ)) →
      gSign.fst = s₁ • explicitSPlus mod α + s₂ • explicitSMinus mod α →
      inner ℝ gSign.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) + ‖ζ‖ ^ 2 ≤
        inner ℝ gSign.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) →
      inner ℝ pTilde.fst Z +
          inner ℝ pTilde.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
          (d + (1 - d) * ((γ ^ 2 + 1) / 2)) * ‖ζ‖ ^ 2 ≤
        lqBellmanVal (explicitConeQ F α) Z x u := by
    intro gSign s₁ s₂ hgSign hc1 hc2 hgfst hgstep
    let pHat : LQBellmanPair n m := (1 - d) • gZ + d • gSign
    have hpHat_mem : pHat ∈ explicitConeQ F α :=
      (convex_explicitConeQ F α) hZ_m hgSign (sub_nonneg.mpr hd_le1) hd_nn (by ring)
    have hpHat_fst : pHat.fst = pTilde.fst := by
      simp only [pHat, gZ, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst, hS0, hgfst]
      rw [hP_fst, ← hc1, ← hc2]; module
    have hhat_bd : inner ℝ pTilde.fst Z +
          inner ℝ pTilde.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
          (d + (1 - d) * ((γ ^ 2 + 1) / 2)) * ‖ζ‖ ^ 2 ≤
        inner ℝ pHat.fst Z + inner ℝ pHat.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
      rw [← hpHat_fst]
      simp only [pHat, gZ, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
        WithLp.toLp_fst, WithLp.toLp_snd, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      linarith [mul_le_mul_of_nonneg_left hzero_step (sub_nonneg.mpr hd_le1),
        mul_le_mul_of_nonneg_left hgstep hd_nn]
    linarith [inner_le_lqBellmanVal (isCompact_explicitConeQ F α) hpHat_mem Z x u]
  by_cases hδ0 : 0 ≤ δ
  · exact hfinish (s₁ := 1) (s₂ := 0) (mem_explicitConeQ_of_gen hmF (α := α) (Or.inr (Or.inl rfl)))
      (by dsimp only [d, δ]; rw [abs_of_nonneg hδ0]; linarith)
      (by dsimp only [d, δ]; rw [abs_of_nonneg hδ0]; linarith) (by simp) hplus_step
  · exact hfinish (s₁ := 0) (s₂ := 1)
      (mem_explicitConeQ_of_gen hmF (α := α) (Or.inr (Or.inr (Or.inl rfl))))
      (by dsimp only [d, δ]; rw [abs_of_neg (lt_of_not_ge hδ0)]; linarith)
      (by dsimp only [d, δ]; rw [abs_of_neg (lt_of_not_ge hδ0)]; linarith) (by simp) hminus_step

private lemma lqBellmanSingleBackup_signPair_le [Nonempty m] [DecidableEq (LQModel n m)]
    {mod : LQModel n m} {α : ℝ} (hα : 0 < α) (hmod : IsPureStateMAlphaModel α mod)
    {p : LQBellmanPair n m} (hp : p ∈ explicitConeQ (insert mod {negInputModel mod}) α)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanSingleBackup p Z x u ≤
      (lqBellmanVal (explicitConeQ (insert mod {negInputModel mod}) α) Z x u : EReal) := by
  classical
  have hγ : 1 < gammaAlpha α := one_lt_gammaAlpha hα
  have hinv_pos : 0 < 1 / (1 - 1 / (gammaAlpha α) ^ 2) :=
    div_pos zero_lt_one (one_sub_inv_gammaAlpha_sq_pos hα)
  obtain ⟨aP, aM, aZ, bP, bM, haP, haM, haZ, hbP, hbM, hsum5, hp_eq⟩ :=
    (mem_explicitConeQ_sign_iff mod α p).mp hp
  let lP := aP + bP; let lM := aM + bM; let lZ := aZ
  have hlP : 0 ≤ lP := add_nonneg haP hbP; have hlM : 0 ≤ lM := add_nonneg haM hbM
  have hl_sum : lP + lM + lZ = 1 := by simp only [lP, lM, lZ]; linarith
  let pTilde : LQBellmanPair n m :=
    lP • WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α) +
    lM • WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α) +
    lZ • WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α)
  have hfst_eq : p.fst = pTilde.fst := by
    rw [hp_eq]; simp only [pTilde, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst]; module
  have hsnd_le : ∀ (ζ : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m),
      inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)) ≤
        inner ℝ pTilde.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)) := fun ζ v ↦ by
    have hdiff : pTilde.snd - p.snd = bP • explicitQPlus mod α + bM • explicitQMinus mod α := by
      rw [hp_eq]; simp only [pTilde, WithLp.add_snd, WithLp.smul_snd, WithLp.toLp_snd]; module
    have hcone : pTilde.snd - p.snd ∈ ProperCone.psdCone (n ⊕ m) := by
      rw [hdiff]; exact (ProperCone.psdCone (n ⊕ m)).add_mem
        ((ProperCone.psdCone (n ⊕ m)).smul_mem (explicitQPlus_mem_psdCone hα hmod.2.1) hbP)
        ((ProperCone.psdCone (n ⊕ m)).smul_mem (explicitQMinus_mem_psdCone hα hmod.2.1) hbM)
    have hnn := ProperCone.inner_nonneg_of_mem_psdCone hcone
      (ProperCone.outerSelf_mem_psdCone (sumPairLp ζ v))
    rw [inner_sub_left] at hnn; linarith
  have hbackup_le : lqBellmanSingleBackup p Z x u ≤ lqBellmanSingleBackup pTilde Z x u := by
    rw [lqBellmanSingleBackup_apply, lqBellmanSingleBackup_apply]
    refine iSup_le fun ζ ↦ le_iSup_of_le ζ (iInf_mono fun ν ↦ EReal.coe_le_coe_iff.mpr ?_)
    rw [hfst_eq]; exact add_le_add le_rfl (pmfFinExpect_real_le ν (hsnd_le ζ))
  refine hbackup_le.trans ?_; rw [lqBellmanSingleBackup_apply]; refine iSup_le fun ζ ↦ ?_
  set γ := gammaAlpha α; set inv1 := 1 / (1 - 1 / γ ^ 2)
  set s := lZ * γ ^ 2; set δ := lP - lM; set d := |δ|
  set base := inner ℝ pTilde.fst Z +
    inner ℝ pTilde.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ))
  have hs_eval : ∀ v, inner ℝ pTilde.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) +
        inv1 * ((1 - s) * ‖v‖ ^ 2 +
          2 * δ * inner ℝ (eucMulVec mod.A ζ) (eucMulVec mod.B v) +
          (1 + s) * ‖eucMulVec mod.A ζ‖ ^ 2) := fun v ↦ by
    rw [show pTilde.snd =
      lP • explicitQPlus mod α + lM • explicitQMinus mod α + lZ • explicitQZero mod α by
        simp [pTilde]]
    exact inner_pureState_snd_combo hα hmod hl_sum ζ v
  have hrewrite : ∀ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      base + pmfFinExpect ν (fun v ↦ inner ℝ pTilde.snd
        (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) =
      pmfFinExpect ν (fun v ↦ base + inner ℝ pTilde.snd
        (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) := fun ν ↦ by
    rw [pmfFinExpect_add, pmfFinExpect_const]
  have hfin_of_witness : ∀ v₀ : EuclideanSpace ℝ m,
      inner ℝ pTilde.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v₀)) ≤
        (d + (1 - d) * ((γ ^ 2 + 1) / 2)) * ‖ζ‖ ^ 2 →
      (⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        ((base + pmfFinExpect ν (fun v ↦ inner ℝ pTilde.snd
          (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) : ℝ) : EReal)) ≤
        (lqBellmanVal (explicitConeQ (insert mod {negInputModel mod}) α) Z x u : EReal) :=
    fun v₀ hv₀ ↦ iInf_le_of_le (pmfFinPure v₀) (EReal.coe_le_coe_iff.mpr (by
      simp only [pmfFinExpect_pmfFinPure]
      have hhat := lqBellmanVal_signHat_ge hα hmod hlP hlM haZ hl_sum Z x u ζ
      dsimp only at hhat; linarith))
  have hd_le_one : d ≤ 1 := by
    have ha := abs_sub lP lM; rw [abs_of_nonneg hlP, abs_of_nonneg hlM] at ha; linarith
  rcases lt_trichotomy 1 s with hs_gt | hs_eq | hs_lt
  · let i₀ : m := Classical.arbitrary m
    let e₀ : EuclideanSpace ℝ m := WithLp.toLp 2 fun j ↦ if j = i₀ then 1 else 0
    have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀, EuclideanSpace.real_norm_sq_eq]
    let c₀ := base + inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) +
      inv1 * (1 + s) * ‖eucMulVec mod.A ζ‖ ^ 2
    let c₁ := inv1 * (2 * δ * inner ℝ (eucMulVec mod.A ζ) (eucMulVec mod.B e₀))
    let c₂ := inv1 * (s - 1); simp_rw [hrewrite]
    exact (iInf_quad_eq_bot _ e₀ c₀ c₁ c₂ (mul_pos hinv_pos (sub_pos.mpr hs_gt)) fun t ↦ by
      dsimp only [c₀, c₁, c₂]
      rw [hs_eval (t • e₀), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₀, mul_one,
        eucMulVec_smul, inner_smul_right]; ring).trans_le bot_le
  · have hs1 : s = 1 := hs_eq.symm
    by_cases hδA : δ ≠ 0 ∧ eucMulVec mod.A ζ ≠ 0
    · obtain ⟨hδ0, hA0⟩ := hδA
      have hA_pos : 0 < ‖eucMulVec mod.A ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA0)
      have hδ_pos : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ0
      let c₀ := base + inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ 0)) +
        inv1 * 2 * ‖eucMulVec mod.A ζ‖ ^ 2
      let c₁ := 2 * inv1 * δ ^ 2 * ‖eucMulVec mod.A ζ‖ ^ 2; simp_rw [hrewrite]
      exact (iInf_linear_eq_bot _ (-(δ • eucMulVec mod.Bᵀ (eucMulVec mod.A ζ))) c₀ c₁
        (by positivity) fun t ↦ by
        dsimp only [c₀, c₁]
        rw [hs_eval (t • -(δ • eucMulVec mod.Bᵀ (eucMulVec mod.A ζ))), hs1, sub_self, zero_mul,
          zero_add, eucMulVec_smul, eucMulVec_neg, eucMulVec_smul, hmod.2.2.2, inner_smul_right,
          inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring).trans_le bot_le
    · push Not at hδA; refine hfin_of_witness 0 ?_
      rw [hs_eval 0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, eucMulVec_zero,
        inner_zero_right, mul_zero, zero_add, hs1]
      have hmζ := hmod.cost_le_norm_sq ζ 0
      by_cases hδ0 : δ = 0
      · have hd0 : d = 0 := by simp [d, hδ0]
        rw [hd0, sub_zero, one_mul, zero_add]
        have hterm := calc inv1 * ((1 + 1) * ‖eucMulVec mod.A ζ‖ ^ 2)
          _ ≤ inv1 * (2 * (α ^ 2 * ‖ζ‖ ^ 2)) := mul_le_mul_of_nonneg_left
              (by linarith [hmod.1.1 ζ]) hinv_pos.le
          _ = ((γ ^ 2 - 1) / 2) * ‖ζ‖ ^ 2 := by rw [← two_mul_inv_mul_sq_eq hα]; ring
        linarith
      · simp only [hδA hδ0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        have h1 : 1 ≤ d + (1 - d) * ((γ ^ 2 + 1) / 2) := by
          nlinarith [hd_le_one, show 1 ≤ (γ ^ 2 + 1) / 2 by nlinarith]
        nlinarith [sq_nonneg ‖ζ‖, hmζ, h1]
  · let v₀ : EuclideanSpace ℝ m := (-(δ / (1 - s))) • eucMulVec mod.Bᵀ (eucMulVec mod.A ζ)
    refine hfin_of_witness v₀ ?_; have hs_ne : 1 - s ≠ 0 := (sub_pos.mpr hs_lt).ne'
    have hnorm_v : ‖v₀‖ ^ 2 = (δ / (1 - s)) ^ 2 * ‖eucMulVec mod.A ζ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hmod.norm_sq_mulVec_transpose]; ring
    have hinner_v : inner ℝ (eucMulVec mod.A ζ) (eucMulVec mod.B v₀) =
        -(δ / (1 - s)) * ‖eucMulVec mod.A ζ‖ ^ 2 := by
      rw [eucMulVec_smul, hmod.2.2.2, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hs_eval v₀, hnorm_v, hinner_v]
    have hcomb : (1 - s) * ((δ / (1 - s)) ^ 2 * ‖eucMulVec mod.A ζ‖ ^ 2) +
        2 * δ * (-(δ / (1 - s)) * ‖eucMulVec mod.A ζ‖ ^ 2) + (1 + s) * ‖eucMulVec mod.A ζ‖ ^ 2 =
        ((1 + s) - d ^ 2 / (1 - s)) * ‖eucMulVec mod.A ζ‖ ^ 2 := by
      rw [sq_abs δ]; field_simp [hs_ne]; ring
    have hpoly_le : (1 + s) - d ^ 2 / (1 - s) ≤ 2 * (1 - d) := by
      have hsq : 0 ≤ (1 - s - d) ^ 2 / (1 - s) := div_nonneg (sq_nonneg _) (sub_pos.mpr hs_lt).le
      have hid : 2 * (1 - d) - ((1 + s) - d ^ 2 / (1 - s)) = (1 - s - d) ^ 2 / (1 - s) := by
        field_simp [hs_ne]; ring
      linarith
    have hmul := calc inv1 * ((1 + s - d ^ 2 / (1 - s)) * ‖eucMulVec mod.A ζ‖ ^ 2)
      _ ≤ inv1 * (2 * (1 - d) * (α ^ 2 * ‖ζ‖ ^ 2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hpoly_le (hmod.1.1 ζ) (sq_nonneg _) (by linarith)) hinv_pos.le
      _ = (1 - d) * ((γ ^ 2 - 1) / 2) * ‖ζ‖ ^ 2 := by rw [← two_mul_inv_mul_sq_eq hα]; ring
    rw [hcomb]; linarith [hmod.cost_le_norm_sq ζ 0]

/-- **Unconditional Section 6 dual Bellman inequality (`\eqref{eqn:BellmanQ}`)**: for
`[Nonempty m]`, `α > 0`, and any `IsPureStateMAlphaModel α mod`,
`F := insert mod {negInputModel mod}` satisfies
`lqBellmanRHS (explicitConeQ F α) Z x u ≤ (lqBellmanVal (explicitConeQ F α) Z x u : EReal)`
without extra exploration assumptions. -/
theorem explicitSignCone_bellmanRHS_le [Nonempty m] [DecidableEq (LQModel n m)]
    {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod : IsPureStateMAlphaModel α mod) (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n))
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    lqBellmanRHS (explicitConeQ (insert mod {negInputModel mod}) α) Z x u ≤
      (lqBellmanVal (explicitConeQ (insert mod {negInputModel mod}) α) Z x u : EReal) := by
  rw [lqBellmanRHS_apply]
  exact iSup₂_le fun p hp ↦ lqBellmanSingleBackup_signPair_le hα hmod hp Z x u

/-- **Unconditional Section 6 minimax Bellman inequality (`\eqref{eqn:BellmanQ}`)**: for
`[Nonempty m]`, `α > 0`, and any `IsPureStateMAlphaModel α mod`,
`F := insert mod {negInputModel mod}` satisfies
`lqBellmanStep (explicitConeQ F α) Z x u ≤ (lqBellmanVal (explicitConeQ F α) Z x u : EReal)`
unconditionally via Sion minimax duality. -/
theorem explicitSignCone_bellmanStep_le [Nonempty m] [DecidableEq (LQModel n m)]
    {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod : IsPureStateMAlphaModel α mod) (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n))
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    lqBellmanStep (explicitConeQ (insert mod {negInputModel mod}) α) Z x u ≤
      (lqBellmanVal (explicitConeQ (insert mod {negInputModel mod}) α) Z x u : EReal) := by
  let F : Finset (LQModel n m) := insert mod {negInputModel mod}
  rw [lqBellmanStep_eq_lqBellmanRHS
    (explicitConeQ_nonempty (F := F) ⟨mod, Finset.mem_insert_self _ _⟩ α)
    (isCompact_explicitConeQ F α) (convex_explicitConeQ F α)]
  exact explicitSignCone_bellmanRHS_le hα hmod Z x u

end PureStateBellmanInequality

/-! ### Sharp Bellman equality `=` under isometric pure-state cost and `‖Ax‖ = α ‖x‖` -/

section SharpBellmanEquality

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma lqBellmanStep_ge_explicitPlus {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hM_eq : ∀ x : EuclideanSpace ℝ n,
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x 0)) = ‖x‖ ^ 2)
    (hM_pure : ∀ (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m),
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
        inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x 0)))
    {F : Finset (LQModel n m)} (hmodF : mod ∈ F)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    ((inner ℝ (explicitSPlus mod α) Z +
        inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : ℝ) :
        EReal) ≤ lqBellmanStep (explicitConeQ F α) Z x u := by
  have hγ : 1 < gammaAlpha α := one_lt_gammaAlpha hα
  have hinv_nn : 0 ≤ 1 / (1 - 1 / (gammaAlpha α) ^ 2) :=
    (div_pos zero_lt_one (one_sub_inv_gammaAlpha_sq_pos hα)).le
  let ζ₀ : EuclideanSpace ℝ n :=
    ((gammaAlpha α) ^ 2 / ((gammaAlpha α) ^ 2 - 1)) • (eucMulVec mod.A x + eucMulVec mod.B u)
  rw [lqBellmanStep_apply]
  refine le_iSup_of_le ζ₀ (le_iInf fun ν ↦ EReal.coe_le_coe_iff.mpr ?_)
  have hle := le_csSup (bddAbove_lqBellmanDist_image (isCompact_explicitConeQ F α)
    (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ₀)) ζ₀ ν)
    ⟨_, mem_explicitConeQ_of_gen hmodF (α := α) (Or.inr (Or.inl rfl)), rfl⟩
  rw [← lqBellmanDistVal_apply] at hle; refine le_trans ?_ hle
  have hnu_ge : ‖ζ₀‖ ^ 2 ≤ pmfFinExpect ν (fun v ↦ inner ℝ (explicitQPlus mod α)
      (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ₀ v))) := by
    rw [← pmfFinExpect_const ν (‖ζ₀‖ ^ 2)]
    refine pmfFinExpect_real_le ν fun v ↦ ?_
    rw [inner_explicitQPlus_outerSelf, hM_pure ζ₀ v, hM_eq ζ₀]
    linarith [mul_nonneg hinv_nn (sq_nonneg ‖eucMulVec mod.A ζ₀ + eucMulVec mod.B v‖)]
  have hquad := quad_sup_zeta_attained hγ (eucMulVec mod.A x + eucMulVec mod.B u)
  change inner ℝ (explicitSPlus mod α) Z +
      inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤
    inner ℝ (explicitSPlus mod α) (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ₀)) +
      pmfFinExpect ν (fun v ↦ inner ℝ (explicitQPlus mod α)
        (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ₀ v)))
  rw [inner_add_right, inner_explicitSPlus_outerSelf, inner_explicitQPlus_outerSelf]
  dsimp only [ζ₀] at hquad hnu_ge ⊢; linarith

private lemma lqBellmanStep_ge_explicitZero [DecidableEq (LQModel n m)]
    {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod : IsPureStateMAlphaModel α mod)
    (hM_eq : ∀ x : EuclideanSpace ℝ n,
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x 0)) = ‖x‖ ^ 2)
    (hA_eq : ∀ ζ : EuclideanSpace ℝ n, ‖eucMulVec mod.A ζ‖ = α * ‖ζ‖)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    ((inner ℝ (explicitSZero mod α) Z +
        inner ℝ (explicitQZero mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : ℝ) :
        EReal) ≤
      lqBellmanStep (explicitConeQ (insert mod {negInputModel mod}) α) Z x u := by
  let F : Finset (LQModel n m) := insert mod {negInputModel mod}
  set γ := gammaAlpha α; have hγ : 1 < γ := one_lt_gammaAlpha hα
  have hγ0 : γ ≠ 0 := by linarith
  have hden : γ ^ 2 - 1 ≠ 0 := by nlinarith
  let w₁ : ℝ := 1 - 1 / γ ^ 2; let w₀ : ℝ := 1 / γ ^ 2
  have hw₁ : 0 < w₁ := one_sub_inv_gammaAlpha_sq_pos hα
  have hw₀ : 0 < w₀ := div_pos zero_lt_one (sq_pos_of_pos (by linarith))
  have hmF : mod ∈ F := Finset.mem_insert_self mod _
  let qPM : LQBellmanPair n m :=
    (1 / 2 : ℝ) • WithLp.toLp 2 (explicitSPlus mod α, explicitQPlus mod α) +
      (1 / 2 : ℝ) • WithLp.toLp 2 (explicitSMinus mod α, explicitQMinus mod α)
  let qStar : LQBellmanPair n m :=
    w₁ • qPM + w₀ • WithLp.toLp 2 (explicitSZero mod α, explicitQZero mod α)
  have hqStar_mem : qStar ∈ explicitConeQ F α := (convex_explicitConeQ F α)
    ((convex_explicitConeQ F α) (mem_explicitConeQ_of_gen hmF (α := α) (Or.inr (Or.inl rfl)))
      (mem_explicitConeQ_of_gen hmF (α := α) (Or.inr (Or.inr (Or.inl rfl))))
      (by norm_num) (by norm_num) (by norm_num))
    (mem_explicitConeQ_of_gen hmF (α := α) (Or.inr (Or.inr (Or.inr rfl))))
    hw₁.le hw₀.le (by simp [w₁, w₀])
  have hqStar_fst : qStar.fst = explicitSZero mod α := by
    have hS0 : explicitSZero mod α =
        (1 / 2 : ℝ) • (explicitSPlus mod α + explicitSMinus mod α) := rfl
    simp only [qStar, qPM, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst]
    rw [← smul_add, ← hS0, ← add_smul]; simp [w₁, w₀]
  let ζ₀ : EuclideanSpace ℝ n := (2 * γ ^ 2 / (γ ^ 2 - 1)) • eucMulVec mod.A x
  rw [lqBellmanStep_apply]
  refine le_iSup_of_le ζ₀ (le_iInf fun ν ↦ EReal.coe_le_coe_iff.mpr ?_)
  have hle := le_csSup (bddAbove_lqBellmanDist_image (isCompact_explicitConeQ F α)
    (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ₀)) ζ₀ ν) ⟨qStar, hqStar_mem, rfl⟩
  rw [← lqBellmanDistVal_apply] at hle; refine le_trans ?_ hle
  have hsnd_eval : ∀ v : EuclideanSpace ℝ m,
      inner ℝ qStar.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ₀ v)) =
        ((γ ^ 2 + 1) / 2) * ‖ζ₀‖ ^ 2 := fun v ↦ by
    simp only [qStar, qPM, WithLp.add_snd, WithLp.smul_snd, WithLp.toLp_snd, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, inner_explicitQPlus_outerSelf,
      inner_explicitQMinus_outerSelf, inner_explicitQZero_outerSelf mod α hmod.1.2.1,
      hmod.2.2.1 ζ₀ v, hM_eq ζ₀]
    have hpar := parallelogram_law_with_norm ℝ (eucMulVec mod.A ζ₀) (eucMulVec mod.B v)
    rw [hmod.1.2.1 v] at hpar
    have hA_sq : ‖eucMulVec mod.A ζ₀‖ ^ 2 = α ^ 2 * ‖ζ₀‖ ^ 2 := by rw [hA_eq ζ₀, mul_pow]
    have hw_sum : w₁ + w₀ = 1 := by simp [w₁, w₀]
    have hw_v : w₁ * (1 / w₁) - w₀ * γ ^ 2 = 0 := by
      simp only [w₁, w₀]; field_simp [hγ0, hden]; ring
    have hw_A : w₁ * (1 / w₁) + w₀ * ((γ ^ 2 + 1) / w₁) = 2 * (1 / w₁) := by
      simp only [w₁, w₀]; field_simp [hγ0, hden]; ring
    linear_combination w₁ * (1 / 2 : ℝ) * (1 / w₁) * hpar + ‖ζ₀‖ ^ 2 * hw_sum +
      ‖v‖ ^ 2 * hw_v + ‖eucMulVec mod.A ζ₀‖ ^ 2 * hw_A +
      (2 * (1 / w₁)) * hA_sq + ‖ζ₀‖ ^ 2 * (two_mul_inv_mul_sq_eq hα)
  have hexp : pmfFinExpect ν (fun v ↦ inner ℝ qStar.snd
      (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ₀ v))) = ((γ ^ 2 + 1) / 2) * ‖ζ₀‖ ^ 2 := by
    simp_rw [hsnd_eval]; exact pmfFinExpect_const ν _
  dsimp only
  rw [hqStar_fst, inner_add_right, hexp, inner_explicitSZero_outerSelf mod α hmod.1.2.1,
    inner_explicitQZero_outerSelf mod α hmod.1.2.1]
  have hquad := quad_sup_zeta_half_attained hγ (eucMulVec mod.A x)
  dsimp only [ζ₀] at hquad ⊢; linarith

/-- **Sharp Section 6 Bellman equality (`\eqref{eqn:BellmanQ}`)**: under `[Nonempty m]`, `α > 0`,
`IsPureStateMAlphaModel α mod`, isometric pure-state cost `⟪M, outerSelf (x, 0)⟫ = ‖x‖^2`, and
`‖Ax‖ = α ‖x‖`, `F := insert mod {negInputModel mod}` satisfies exact equality
`lqBellmanStep (explicitConeQ F α) Z x u = (lqBellmanVal (explicitConeQ F α) Z x u : EReal)`. -/
theorem explicitSignCone_bellmanStep_eq [Nonempty m] [DecidableEq (LQModel n m)]
    {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod : IsPureStateMAlphaModel α mod)
    (hM_eq : ∀ x : EuclideanSpace ℝ n,
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x 0)) = ‖x‖ ^ 2)
    (hA_eq : ∀ ζ : EuclideanSpace ℝ n, ‖eucMulVec mod.A ζ‖ = α * ‖ζ‖)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanStep (explicitConeQ (insert mod {negInputModel mod}) α) Z x u =
      (lqBellmanVal (explicitConeQ (insert mod {negInputModel mod}) α) Z x u : EReal) := by
  let F : Finset (LQModel n m) := insert mod {negInputModel mod}
  refine le_antisymm (explicitSignCone_bellmanStep_le hα hmod Z x u) ?_
  have hQ_ne := explicitConeQ_nonempty (F := F) ⟨mod, Finset.mem_insert_self _ _⟩ α
  have hstep_le := explicitSignCone_bellmanStep_le hα hmod Z x u
  have hstep_ge0 := lqBellmanStep_ge_explicitPlus (F := F) hα hM_eq hmod.2.2.1
    (Finset.mem_insert_self _ _) Z x u
  set c : ℝ := (lqBellmanStep (explicitConeQ F α) Z x u).toReal
  have hc_eq : (c : EReal) = lqBellmanStep (explicitConeQ F α) Z x u :=
    EReal.coe_toReal (lt_of_le_of_lt hstep_le (EReal.coe_lt_top _)).ne
      (lt_of_lt_of_le (EReal.bot_lt_coe _) hstep_ge0).ne'
  rw [← hc_eq, EReal.coe_le_coe_iff, lqBellmanVal_le_iff hQ_ne (isCompact_explicitConeQ F α)]
  intro p hp
  obtain ⟨aP, aM, aZ, bP, bM, haP, haM, haZ, hbP, hbM, hsum5, hp_eq⟩ :=
    (mem_explicitConeQ_sign_iff mod α p).mp hp
  have hP_le : inner ℝ (explicitSPlus mod α) Z +
      inner ℝ (explicitQPlus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤ c :=
    EReal.coe_le_coe_iff.mp (hstep_ge0.trans_eq hc_eq.symm)
  have hM_le : inner ℝ (explicitSMinus mod α) Z +
      inner ℝ (explicitQMinus mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤ c := by
    have hneg := lqBellmanStep_ge_explicitPlus (mod := negInputModel mod) (F := F) hα hM_eq
      hmod.negInputModel.2.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) Z x u
    rw [← explicitSMinus_eq_explicitSPlus_negInputModel, ← explicitQMinus_eq] at hneg
    exact EReal.coe_le_coe_iff.mp (hneg.trans_eq hc_eq.symm)
  have hZ_le : inner ℝ (explicitSZero mod α) Z +
      inner ℝ (explicitQZero mod α) (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤ c :=
    EReal.coe_le_coe_iff.mp
      ((lqBellmanStep_ge_explicitZero hα hmod hM_eq hA_eq Z x u).trans_eq hc_eq.symm)
  have hP0_le : inner ℝ (explicitSPlus mod α) Z ≤ c := by
    linarith [ProperCone.inner_nonneg_of_mem_psdCone (explicitQPlus_mem_psdCone hα hmod.2.1)
      (ProperCone.outerSelf_mem_psdCone (sumPairLp x u))]
  have hM0_le : inner ℝ (explicitSMinus mod α) Z ≤ c := by
    linarith [ProperCone.inner_nonneg_of_mem_psdCone (explicitQMinus_mem_psdCone hα hmod.2.1)
      (ProperCone.outerSelf_mem_psdCone (sumPairLp x u))]
  rw [hp_eq]
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_zero_left, mul_zero, add_zero]
  have h := add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hP_le haP) (mul_le_mul_of_nonneg_left hM_le haM))
    (mul_le_mul_of_nonneg_left hZ_le haZ)) (mul_le_mul_of_nonneg_left hP0_le hbP))
    (mul_le_mul_of_nonneg_left hM0_le hbM)
  linarith [show (aP + aM + aZ + bP + bM) * c = c by rw [hsum5, one_mul]]

/-- **Sharp Section 6 dual Bellman equality (`\eqref{eqn:BellmanQ}`)**: under the same pure-state
assumptions,
`lqBellmanRHS (explicitConeQ F α) Z x u = (lqBellmanVal (explicitConeQ F α) Z x u : EReal)`. -/
theorem explicitSignCone_bellmanRHS_eq [Nonempty m] [DecidableEq (LQModel n m)]
    {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod : IsPureStateMAlphaModel α mod)
    (hM_eq : ∀ x : EuclideanSpace ℝ n,
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x 0)) = ‖x‖ ^ 2)
    (hA_eq : ∀ ζ : EuclideanSpace ℝ n, ‖eucMulVec mod.A ζ‖ = α * ‖ζ‖)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanRHS (explicitConeQ (insert mod {negInputModel mod}) α) Z x u =
      (lqBellmanVal (explicitConeQ (insert mod {negInputModel mod}) α) Z x u : EReal) := by
  let F : Finset (LQModel n m) := insert mod {negInputModel mod}
  rw [← lqBellmanStep_eq_lqBellmanRHS
    (explicitConeQ_nonempty (F := F) ⟨mod, Finset.mem_insert_self _ _⟩ α)
    (isCompact_explicitConeQ F α) (convex_explicitConeQ F α)]
  exact explicitSignCone_bellmanStep_eq hα hmod hM_eq hA_eq Z x u

end SharpBellmanEquality

/-! ### Closed-loop causal randomized sign-switching law and gain bound -/

section ClosedLoopSignLaw

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Causal sign-discrepancy statistic `∑_{k < t} ⟪B u_k, x_{k+1} - A x_k⟫` accumulated along
an observed state/input trajectory. -/
@[expose] noncomputable def pureStateDiff (mod : LQModel n m) (t : ℕ)
    (xs : Fin (t + 1) → EuclideanSpace ℝ n) (us : Fin t → EuclideanSpace ℝ m) : ℝ :=
  ∑ k : Fin t, inner ℝ (eucMulVec mod.B (us k)) (xs k.succ - eucMulVec mod.A (xs k.castSucc))

/-- Definitional formula for `pureStateDiff`. -/
lemma pureStateDiff_def (mod : LQModel n m) (t : ℕ)
    (xs : Fin (t + 1) → EuclideanSpace ℝ n) (us : Fin t → EuclideanSpace ℝ m) :
    pureStateDiff mod t xs us =
      ∑ k : Fin t,
        inner ℝ (eucMulVec mod.B (us k)) (xs k.succ - eucMulVec mod.A (xs k.castSucc)) := rfl

/-- At `t = 0`, `pureStateDiff` vanishes. -/
@[simp] lemma pureStateDiff_zero (mod : LQModel n m) (xs : Fin 1 → EuclideanSpace ℝ n)
    (us : Fin 0 → EuclideanSpace ℝ m) : pureStateDiff mod 0 xs us = 0 := by
  simp [pureStateDiff_def]

private lemma pureStateDiff_snoc (mod : LQModel n m) (t : ℕ)
    (τ : Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m)
    (xNext : EuclideanSpace ℝ n) (uNext : EuclideanSpace ℝ m) :
    pureStateDiff mod (t + 1) (fun i ↦ (Fin.snoc (α := fun _ ↦ _) τ (xNext, uNext) i).1)
        (fun k ↦ (Fin.snoc (α := fun _ ↦ _) τ (xNext, uNext) k.castSucc).2) =
      pureStateDiff mod t (fun i ↦ (τ i).1) (fun k ↦ (τ k.castSucc).2) +
        inner ℝ (eucMulVec mod.B (τ (Fin.last t)).2)
          (xNext - eucMulVec mod.A (τ (Fin.last t)).1) := by
  rw [pureStateDiff_def, pureStateDiff_def, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    (by simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last])
  rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]

private lemma pureStateDiff_hist_snoc (mod : LQModel n m) (t : ℕ)
    (τ : Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m) (xNext : EuclideanSpace ℝ n) :
    pureStateDiff mod (t + 1) (Fin.snoc (α := fun _ ↦ _) (fun i ↦ (τ i).1) xNext)
        (fun i ↦ (τ i).2) =
      pureStateDiff mod t (fun i ↦ (τ i).1) (fun k ↦ (τ k.castSucc).2) +
        inner ℝ (eucMulVec mod.B (τ (Fin.last t)).2)
          (xNext - eucMulVec mod.A (τ (Fin.last t)).1) := by
  rw [pureStateDiff_def, pureStateDiff_def, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    (by simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc])
  rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Explicit closed-loop causal randomized sign-switching policy: sets `u₀ = 0`, explores with
`symTwoPointPMF (Bᵀ A x_t)` when `pureStateDiff = 0`, and otherwise commits to `∓ Bᵀ A x_t`
matching the identified input sign. -/
noncomputable def pureStateSignLaw (mod : LQModel n m) : LQCausalRandLaw n m := fun t xs us ↦
  if t = 0 then pmfFinPure 0 else
  let diff := pureStateDiff mod t xs us
  let uHat := eucMulVec mod.Bᵀ (eucMulVec mod.A (xs (Fin.last t)))
  if diff = 0 then symTwoPointPMF uHat
  else if 0 < diff then pmfFinPure (-uHat)
  else pmfFinPure uHat

/-- Definitional formula for `pureStateSignLaw`. -/
lemma pureStateSignLaw_def (mod : LQModel n m) (t : ℕ)
    (xs : Fin (t + 1) → EuclideanSpace ℝ n) (us : Fin t → EuclideanSpace ℝ m) :
    pureStateSignLaw mod t xs us =
      if t = 0 then pmfFinPure 0 else
      let diff := pureStateDiff mod t xs us
      let uHat := eucMulVec mod.Bᵀ (eucMulVec mod.A (xs (Fin.last t)))
      if diff = 0 then symTwoPointPMF uHat
      else if 0 < diff then pmfFinPure (-uHat)
      else pmfFinPure uHat := by rfl

/-- Non-negative Lyapunov potential tracking state norm squared and signed discrepancy `d`. -/
@[expose] noncomputable def pureStatePotential (γ xSq d : ℝ) : ℝ :=
  if 0 ≤ d then max xSq (γ ^ 2 * xSq - 4 * γ ^ 2 * d)
  else max (γ ^ 2 * xSq) (xSq - 4 * γ ^ 2 * d)

/-- Definitional formula for `pureStatePotential`. -/
lemma pureStatePotential_def (γ xSq d : ℝ) :
    pureStatePotential γ xSq d =
      if 0 ≤ d then max xSq (γ ^ 2 * xSq - 4 * γ ^ 2 * d)
      else max (γ ^ 2 * xSq) (xSq - 4 * γ ^ 2 * d) := rfl

/-- `pureStatePotential γ 0 0 = 0`. -/
@[simp] lemma pureStatePotential_zero (γ : ℝ) : pureStatePotential γ 0 0 = 0 := by
  simp [pureStatePotential_def]

/-- `pureStatePotential γ xSq d ≥ 0` whenever `xSq ≥ 0`. -/
lemma pureStatePotential_nonneg {γ xSq d : ℝ} (hx : 0 ≤ xSq) :
    0 ≤ pureStatePotential γ xSq d := by
  rw [pureStatePotential_def]
  split_ifs
  · exact le_trans hx (le_max_left _ _)
  · exact le_trans (mul_nonneg (sq_nonneg γ) hx) (le_max_left _ _)

private lemma pureStatePotential_zero_d {γ r : ℝ} (hγ : 1 ≤ γ ^ 2) (hr : 0 ≤ r) :
    pureStatePotential γ r 0 = γ ^ 2 * r := by
  rw [pureStatePotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), mul_zero,
    sub_zero, max_eq_right (le_mul_of_one_le_left hr hγ)]

private lemma pureStatePotential_step_neg {α : ℝ} (hα : 0 < α)
    {x y w : EuclideanSpace ℝ n} (hy : ‖y‖ ^ 2 ≤ α ^ 2 * ‖x‖ ^ 2) {d : ℝ} (hd : 0 ≤ d) :
    ‖x‖ ^ 2 + pureStatePotential (gammaAlpha α) (‖w‖ ^ 2) (d + ‖y‖ ^ 2 - inner ℝ y w) -
        (gammaAlpha α) ^ 2 * ‖w‖ ^ 2 ≤
      pureStatePotential (gammaAlpha α) (‖x‖ ^ 2) d := by
  set γ := gammaAlpha α; have hγ : 1 < γ := one_lt_gammaAlpha hα
  have hden : 0 < γ ^ 2 - 1 := by nlinarith
  have hΦ_ge : ‖x‖ ^ 2 ≤ pureStatePotential γ (‖x‖ ^ 2) d ∧
      γ ^ 2 * ‖x‖ ^ 2 - 4 * γ ^ 2 * d ≤ pureStatePotential γ (‖x‖ ^ 2) d := by
    rw [pureStatePotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  rw [pureStatePotential_def]
  split_ifs with hd'
  · have hmax : max (‖w‖ ^ 2) (γ ^ 2 * ‖w‖ ^ 2 - 4 * γ ^ 2 * (d + ‖y‖ ^ 2 - inner ℝ y w)) ≤
        pureStatePotential γ (‖x‖ ^ 2) d - ‖x‖ ^ 2 + γ ^ 2 * ‖w‖ ^ 2 :=
      max_le (by nlinarith [sq_nonneg ‖w‖])
        (by linarith [mul_nonneg (by positivity : 0 ≤ 4 * γ ^ 2) hd', hΦ_ge.1])
    linarith
  · have h4ag : 4 * α ^ 2 * γ ^ 2 = (γ ^ 2 - 1) ^ 2 := by
      rw [show 4 * α ^ 2 * γ ^ 2 = (2 * α * γ) ^ 2 by ring, ← gammaAlpha_sq_sub_one α]
    have h4yg : 4 * γ ^ 2 * ‖y‖ ^ 2 ≤ (γ ^ 2 - 1) ^ 2 * ‖x‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 4 * γ ^ 2)
      linarith [show 4 * γ ^ 2 * (α ^ 2 * ‖x‖ ^ 2) = (γ ^ 2 - 1) ^ 2 * ‖x‖ ^ 2 by rw [← h4ag]; ring]
    have hcomb : (γ ^ 2 - 1) * (4 * γ ^ 2 * inner ℝ y w - 4 * γ ^ 2 * ‖y‖ ^ 2 -
          (γ ^ 2 - 1) * ‖x‖ ^ 2 - (γ ^ 2 - 1) * ‖w‖ ^ 2) =
        -(‖(γ ^ 2 - 1) • w - (2 * γ ^ 2) • y‖ ^ 2) +
          (4 * γ ^ 2 * ‖y‖ ^ 2 - (γ ^ 2 - 1) ^ 2 * ‖x‖ ^ 2) := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_comm]; ring
    have hnonpos : 4 * γ ^ 2 * inner ℝ y w - 4 * γ ^ 2 * ‖y‖ ^ 2 -
        (γ ^ 2 - 1) * ‖x‖ ^ 2 - (γ ^ 2 - 1) * ‖w‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right
        (by linarith [sq_nonneg ‖(γ ^ 2 - 1) • w - (2 * γ ^ 2) • y‖, hcomb]) hden
    linarith [max_le (by linarith [hΦ_ge.1] : γ ^ 2 * ‖w‖ ^ 2 ≤
        pureStatePotential γ (‖x‖ ^ 2) d - ‖x‖ ^ 2 + γ ^ 2 * ‖w‖ ^ 2)
      (by linarith [hΦ_ge.2] : ‖w‖ ^ 2 - 4 * γ ^ 2 * (d + ‖y‖ ^ 2 - inner ℝ y w) ≤
        pureStatePotential γ (‖x‖ ^ 2) d - ‖x‖ ^ 2 + γ ^ 2 * ‖w‖ ^ 2)]

private lemma pureStatePotential_step_pos {α : ℝ} (hα : 0 < α)
    {x y w : EuclideanSpace ℝ n} (hy : ‖y‖ ^ 2 ≤ α ^ 2 * ‖x‖ ^ 2) {d : ℝ} (hd : d ≤ 0) :
    ‖x‖ ^ 2 + pureStatePotential (gammaAlpha α) (‖(2 : ℝ) • y + w‖ ^ 2)
          (d + ‖y‖ ^ 2 + inner ℝ y w) -
        (gammaAlpha α) ^ 2 * ‖w‖ ^ 2 ≤
      pureStatePotential (gammaAlpha α) (‖x‖ ^ 2) d := by
  set γ := gammaAlpha α; have hγ : 1 < γ := one_lt_gammaAlpha hα
  have hγ_sq : 1 < γ ^ 2 := by nlinarith
  have hΦ_ge : γ ^ 2 * ‖x‖ ^ 2 ≤ pureStatePotential γ (‖x‖ ^ 2) d ∧
      ‖x‖ ^ 2 - 4 * γ ^ 2 * d ≤ pureStatePotential γ (‖x‖ ^ 2) d := by
    rw [pureStatePotential_def]; split_ifs with h
    · have hd0 : d = 0 := le_antisymm hd h; subst hd0
      simp only [mul_zero, sub_zero]; exact ⟨le_max_right _ _, le_max_left _ _⟩
    · exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hnorm_2yw : ‖(2 : ℝ) • y + w‖ ^ 2 = ‖w‖ ^ 2 + 4 * (‖y‖ ^ 2 + inner ℝ y w) := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left,
      RCLike.conj_to_real, real_inner_comm]; ring
  rw [pureStatePotential_def]
  split_ifs with hd'
  · have hbr1 : ‖(2 : ℝ) • y + w‖ ^ 2 ≤
        pureStatePotential γ (‖x‖ ^ 2) d - ‖x‖ ^ 2 + γ ^ 2 * ‖w‖ ^ 2 := by
      have hq := quad_sup_zeta_le hγ ((2 : ℝ) • y) ((2 : ℝ) • y + w)
      rw [show (2 : ℝ) • y - ((2 : ℝ) • y + w) = -w by abel, norm_neg] at hq
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 4))
        (div_pos zero_lt_one (one_sub_inv_gammaAlpha_sq_pos hα)).le
      have hnorm2y : ‖(2 : ℝ) • y‖ ^ 2 = 4 * ‖y‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      rw [← hnorm2y, show 1 / (1 - 1 / γ ^ 2) * (4 * (α ^ 2 * ‖x‖ ^ 2)) =
        (4 * α ^ 2 / (1 - 1 / γ ^ 2)) * ‖x‖ ^ 2 by ring, four_mul_sq_div_eq hα] at h1
      linarith [hΦ_ge.1]
    have hbr2 : γ ^ 2 * ‖(2 : ℝ) • y + w‖ ^ 2 - 4 * γ ^ 2 * (d + ‖y‖ ^ 2 + inner ℝ y w) ≤
        pureStatePotential γ (‖x‖ ^ 2) d - ‖x‖ ^ 2 + γ ^ 2 * ‖w‖ ^ 2 := by
      rw [hnorm_2yw]; linarith [hΦ_ge.2]
    linarith [max_le hbr1 hbr2]
  · have hd'_neg : 4 * γ ^ 2 * (d + ‖y‖ ^ 2 + inner ℝ y w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hd')
    have hz_nn : 0 ≤ ‖w‖ ^ 2 + 4 * (‖y‖ ^ 2 + inner ℝ y w) := hnorm_2yw ▸ sq_nonneg _
    have hbr1 : γ ^ 2 * ‖(2 : ℝ) • y + w‖ ^ 2 ≤
        pureStatePotential γ (‖x‖ ^ 2) d - ‖x‖ ^ 2 + γ ^ 2 * ‖w‖ ^ 2 := by
      rw [hnorm_2yw]; linarith [hΦ_ge.2]
    have hbr2 : ‖(2 : ℝ) • y + w‖ ^ 2 - 4 * γ ^ 2 * (d + ‖y‖ ^ 2 + inner ℝ y w) ≤
        pureStatePotential γ (‖x‖ ^ 2) d - ‖x‖ ^ 2 + γ ^ 2 * ‖w‖ ^ 2 := by
      rw [hnorm_2yw]; nlinarith [hΦ_ge.2]
    linarith [max_le hbr1 hbr2]

private lemma pureStatePotential_step_zero {α : ℝ} (hα : 0 < α)
    {x y w : EuclideanSpace ℝ n} (hy : ‖y‖ ^ 2 ≤ α ^ 2 * ‖x‖ ^ 2) :
    ‖x‖ ^ 2 + (1 / 2 : ℝ) * pureStatePotential (gammaAlpha α) (‖w‖ ^ 2)
          (‖y‖ ^ 2 - inner ℝ y w) +
        (1 / 2 : ℝ) * pureStatePotential (gammaAlpha α) (‖(2 : ℝ) • y + w‖ ^ 2)
          (‖y‖ ^ 2 + inner ℝ y w) -
        (gammaAlpha α) ^ 2 * ‖w‖ ^ 2 ≤
      (gammaAlpha α) ^ 2 * ‖x‖ ^ 2 := by
  have h1 := pureStatePotential_step_neg hα (w := w) hy le_rfl
  have h2 := pureStatePotential_step_pos hα (w := w) hy le_rfl
  have hγ := one_lt_gammaAlpha hα
  rw [pureStatePotential_zero_d (by nlinarith) (sq_nonneg _)] at h1 h2
  simp only [zero_add] at h1 h2; linarith

private lemma pureStatePotential_step_expect {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod : IsPureStateMAlphaModel α mod) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (t : ℕ) (ht : t ≠ 0) (xs : Fin (t + 1) → EuclideanSpace ℝ n) (us : Fin t → EuclideanSpace ℝ m)
    (w : EuclideanSpace ℝ n) :
    let x := xs (Fin.last t)
    let diff := pureStateDiff mod t xs us
    let d := s * diff
    pmfFinExpect (pureStateSignLaw mod t xs us) (fun v ↦
        inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x v)) +
          pureStatePotential (gammaAlpha α)
            (‖eucMulVec mod.A x + s • eucMulVec mod.B v + w‖ ^ 2)
            (s * (diff + inner ℝ (eucMulVec mod.B v) (s • eucMulVec mod.B v + w)))) ≤
      pureStatePotential (gammaAlpha α) (‖x‖ ^ 2) d + (gammaAlpha α) ^ 2 * ‖w‖ ^ 2 := by
  dsimp only
  set x := xs (Fin.last t); set diff := pureStateDiff mod t xs us; set d := s * diff
  set uHat := eucMulVec mod.Bᵀ (eucMulVec mod.A x)
  have hBuHat : eucMulVec mod.B uHat = eucMulVec mod.A x := hmod.2.2.2 (eucMulVec mod.A x)
  have hy : ‖eucMulVec mod.A x‖ ^ 2 ≤ α ^ 2 * ‖x‖ ^ 2 := hmod.1.1 x
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hstep_val : ∀ (ε : ℝ), ε = 1 ∨ ε = -1 →
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x (ε • uHat))) +
        pureStatePotential (gammaAlpha α)
          (‖eucMulVec mod.A x + s • eucMulVec mod.B (ε • uHat) + w‖ ^ 2)
          (s * (diff + inner ℝ (eucMulVec mod.B (ε • uHat))
            (s • eucMulVec mod.B (ε • uHat) + w))) ≤
      ‖x‖ ^ 2 +
        if s * ε = 1 then
          pureStatePotential (gammaAlpha α) (‖(2 : ℝ) • eucMulVec mod.A x + w‖ ^ 2)
            (d + ‖eucMulVec mod.A x‖ ^ 2 + inner ℝ (eucMulVec mod.A x) w)
        else
          pureStatePotential (gammaAlpha α) (‖w‖ ^ 2)
            (d + ‖eucMulVec mod.A x‖ ^ 2 - inner ℝ (eucMulVec mod.A x) w) := fun ε hε ↦ by
    have hcost := hmod.cost_le_norm_sq x (ε • uHat)
    have hB1 : eucMulVec mod.B (ε • uHat) = ε • eucMulVec mod.A x := by rw [eucMulVec_smul, hBuHat]
    have hB : s • eucMulVec mod.B (ε • uHat) = (s * ε) • eucMulVec mod.A x := by rw [hB1, smul_smul]
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hd_eq : s * (diff + inner ℝ (eucMulVec mod.B (ε • uHat))
          (s • eucMulVec mod.B (ε • uHat) + w)) =
        d + ‖eucMulVec mod.A x‖ ^ 2 + (s * ε) * inner ℝ (eucMulVec mod.A x) w := by
      rw [hB, hB1, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      linear_combination ‖eucMulVec mod.A x‖ ^ 2 * (s * s * hε2 + hs2)
    rw [hd_eq, hB]
    rcases (show s * ε = 1 ∨ s * ε = -1 by
        rcases hs with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num) with hpos | hneg
    · rw [hpos, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul, one_mul,
        show eucMulVec mod.A x + eucMulVec mod.A x + w = (2 : ℝ) • eucMulVec mod.A x + w by
          module]; linarith
    · rw [hneg, ite_eq_right_iff.mpr (by norm_num),
        show eucMulVec mod.A x + (-1 : ℝ) • eucMulVec mod.A x + w = w by module,
        show d + ‖eucMulVec mod.A x‖ ^ 2 + -1 * inner ℝ (eucMulVec mod.A x) w =
          d + ‖eucMulVec mod.A x‖ ^ 2 - inner ℝ (eucMulVec mod.A x) w by ring]; linarith
  rw [pureStateSignLaw_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]; dsimp only
  change pmfFinExpect (if diff = 0 then symTwoPointPMF uHat else
      if 0 < diff then pmfFinPure (-uHat) else pmfFinPure uHat) _ ≤ _
  split_ifs with hdiff0 hdiff_pos
  · have hd0 : d = 0 := by simp [d, hdiff0]
    rw [pmfFinExpect_symTwoPointPMF, smul_eq_mul, smul_eq_mul]
    have hp := hstep_val 1 (Or.inl rfl); have hm := hstep_val (-1) (Or.inr rfl)
    simp only [one_smul, neg_one_smul] at hp hm
    have hγ := one_lt_gammaAlpha hα
    have hzero := pureStatePotential_step_zero hα (w := w) hy
    rw [hd0, pureStatePotential_zero_d (by nlinarith) (sq_nonneg _)]
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul, mul_neg, mul_one, neg_neg,
      show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, hd0, zero_add] at hp hm ⊢ <;> linarith
  · rw [pmfFinExpect_pmfFinPure]
    have hm := hstep_val (-1) (Or.inr rfl); simp only [neg_one_smul] at hm
    rcases hs with rfl | rfl <;>
      simp only [one_mul, neg_mul, mul_neg, mul_one, neg_neg,
        show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hm ⊢
    · linarith [pureStatePotential_step_neg hα (w := w) hy (d := d) (by dsimp [d]; linarith)]
    · linarith [pureStatePotential_step_pos hα (w := w) hy (d := d) (by dsimp [d]; linarith)]
  · rw [pmfFinExpect_pmfFinPure]
    have hp := hstep_val 1 (Or.inl rfl); simp only [one_smul] at hp
    have hdiff_le := not_lt.mp hdiff_pos
    rcases hs with rfl | rfl <;>
      simp only [one_mul, neg_mul, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hp ⊢
    · linarith [pureStatePotential_step_pos hα (w := w) hy (d := d) (by dsimp [d]; linarith)]
    · linarith [pureStatePotential_step_neg hα (w := w) hy (d := d) (by dsimp [d]; linarith)]

private lemma lqRandTrajPMF_potential_step {mod m' : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod : IsPureStateMAlphaModel α mod) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hmA : m'.A = mod.A) (hmB : m'.B = s • mod.B) (hmM : m'.M = mod.M)
    (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    let Φ : ℕ → ℝ := fun k ↦ pmfFinExpect (lqRandTrajPMF m' (pureStateSignLaw mod) w k)
      (fun τ ↦ pureStatePotential (gammaAlpha α) (‖(τ (Fin.last k)).1‖ ^ 2)
        (s * pureStateDiff mod k (fun i ↦ (τ i).1) (fun j ↦ (τ j.castSucc).2)))
    pmfFinExpect (lqRandTrajPMF m' (pureStateSignLaw mod) w t)
        (fun τ ↦ inner ℝ m'.M
          (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2))) +
      Φ (t + 1) ≤ Φ t + (gammaAlpha α) ^ 2 * ‖w t‖ ^ 2 := by
  dsimp only
  have heuc_B : ∀ v, eucMulVec m'.B v = s • eucMulVec mod.B v := fun v ↦ by
    ext i; simp [hmB, eucMulVec_apply, Matrix.smul_mulVec]
  have hsucc_exp : ∀ (k : ℕ) (f : _ → ℝ),
      pmfFinExpect (lqRandTrajPMF m' (pureStateSignLaw mod) w (k + 1)) f =
        pmfFinExpect (lqRandTrajPMF m' (pureStateSignLaw mod) w k) fun τ ↦
          let xN := eucMulVec m'.A (τ (Fin.last k)).1 + eucMulVec m'.B (τ (Fin.last k)).2 + w k
          pmfFinExpect (pureStateSignLaw mod (k + 1) (Fin.snoc (fun i ↦ (τ i).1) xN)
            (fun i ↦ (τ i).2)) fun uN ↦ f (Fin.snoc (α := fun _ ↦ _) τ (xN, uN)) := fun k f ↦ by
    rw [lqRandTrajPMF_succ, pmfFinExpect_bind]
    exact Finset.sum_congr rfl fun τ _ ↦ by dsimp only; rw [pmfFinExpect_map]
  have hΦ_succ : ∀ k,
      pmfFinExpect (lqRandTrajPMF m' (pureStateSignLaw mod) w (k + 1)) (fun τ ↦
        pureStatePotential (gammaAlpha α) (‖(τ (Fin.last (k + 1))).1‖ ^ 2)
          (s * pureStateDiff mod (k + 1) (fun i ↦ (τ i).1) (fun j ↦ (τ j.castSucc).2))) =
      pmfFinExpect (lqRandTrajPMF m' (pureStateSignLaw mod) w k) fun τ ↦
        pureStatePotential (gammaAlpha α)
          (‖eucMulVec mod.A (τ (Fin.last k)).1 +
            s • eucMulVec mod.B (τ (Fin.last k)).2 + w k‖ ^ 2)
          (s * (pureStateDiff mod k (fun i ↦ (τ i).1) (fun j ↦ (τ j.castSucc).2) +
            inner ℝ (eucMulVec mod.B (τ (Fin.last k)).2)
              (s • eucMulVec mod.B (τ (Fin.last k)).2 + w k))) := fun k ↦ by
    rw [hsucc_exp]; refine Finset.sum_congr rfl fun τ _ ↦ ?_; dsimp only
    simp_rw [Fin.snoc_last, pureStateDiff_snoc, hmA, heuc_B, add_assoc, add_sub_cancel_left,
      pmfFinExpect_const]
  rw [hΦ_succ t]
  cases t with
  | zero =>
    rw [lqRandTrajPMF_zero, pmfFinExpect_map, pmfFinExpect_map, pmfFinExpect_map,
      show pureStateSignLaw mod 0 (fun _ ↦ 0) Fin.elim0 = pmfFinPure 0 by
        simp [pureStateSignLaw_def],
      pmfFinExpect_pmfFinPure, pmfFinExpect_pmfFinPure, pmfFinExpect_pmfFinPure]
    simp only [hmM, sumPairLp_zero, Matrix.SymmFrobenius.outerSelf_zero, inner_zero_right,
      eucMulVec_zero, smul_zero, add_zero, zero_add, inner_zero_left, pureStateDiff_zero,
      mul_zero, norm_zero, zero_pow two_ne_zero, pureStatePotential_zero]
    have hγ := one_lt_gammaAlpha hα; rw [pureStatePotential_zero_d (by nlinarith) (sq_nonneg _)]
  | succ k =>
    rw [← pmfFinExpect_add, ← pmfFinExpect_const
      (lqRandTrajPMF m' (pureStateSignLaw mod) w (k + 1)) ((gammaAlpha α) ^ 2 * ‖w (k + 1)‖ ^ 2),
      ← pmfFinExpect_add, hsucc_exp k, hsucc_exp k]
    refine pmfFinExpect_real_le _ fun τ ↦ ?_; dsimp only
    simp_rw [Fin.snoc_last, hmM, pureStateDiff_snoc, ← pureStateDiff_hist_snoc]
    rw [pmfFinExpect_const]
    have hstep := pureStatePotential_step_expect hα hmod hs (k + 1) (Nat.succ_ne_zero k)
      (Fin.snoc (fun i ↦ (τ i).1)
        (eucMulVec m'.A (τ (Fin.last k)).1 + eucMulVec m'.B (τ (Fin.last k)).2 + w k))
      (fun i ↦ (τ i).2) (w (k + 1))
    dsimp only at hstep; rw [Fin.snoc_last] at hstep; exact hstep

/-- **Closed-loop causal randomized gain-bound theorem (`Section 6`)**: for `α > 0`
and any `IsPureStateMAlphaModel α mod`, the single causal randomized sign-switching policy
`pureStateSignLaw mod` achieves the exact `(gammaAlpha α)^2` gain bound simultaneously on both
`mod` and `negInputModel mod` for all disturbances `w` and all horizons `T`. -/
theorem pureStateSignLaw_gainBound {mod : LQModel n m} {α : ℝ} (hα : 0 < α)
    (hmod : IsPureStateMAlphaModel α mod) :
    ∀ m' ∈ ({mod, negInputModel mod} : Set (LQModel n m)),
      ∀ (w : ℕ → EuclideanSpace ℝ n) (T : ℕ),
        lqRandAccumCost m' (pureStateSignLaw mod) w T ≤
          (gammaAlpha α) ^ 2 * ∑ t ∈ Finset.range T, ‖w t‖ ^ 2 := by
  intro m' hm' w T; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm'
  obtain ⟨s, hs, hmA, hmB, hmM⟩ :
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ m'.A = mod.A ∧ m'.B = s • mod.B ∧ m'.M = mod.M := by
    rcases hm' with rfl | rfl
    · exact ⟨1, Or.inl rfl, rfl, (one_smul _ _).symm, rfl⟩
    · exact ⟨-1, Or.inr rfl, rfl, by simp [negInputModel_def], rfl⟩
  let μ := pureStateSignLaw mod
  let Φ : ℕ → ℝ := fun t ↦ pmfFinExpect (lqRandTrajPMF m' μ w t)
    (fun τ ↦ pureStatePotential (gammaAlpha α) (‖(τ (Fin.last t)).1‖ ^ 2)
      (s * pureStateDiff mod t (fun i ↦ (τ i).1) (fun j ↦ (τ j.castSucc).2)))
  have hΦ0 : Φ 0 = 0 := by
    simp only [Φ, lqRandTrajPMF_zero, pmfFinExpect_map, pureStateDiff_zero, mul_zero,
      norm_zero, zero_pow two_ne_zero, pureStatePotential_zero, pmfFinExpect_const]
  have hΦ_nonneg : ∀ t : ℕ, 0 ≤ Φ t := fun t ↦ by
    dsimp only [Φ]; rw [← pmfFinExpect_const (lqRandTrajPMF m' μ w t) (0 : ℝ)]
    exact pmfFinExpect_real_le _ fun τ ↦ pureStatePotential_nonneg (sq_nonneg _)
  have htele : lqRandAccumCost m' μ w T + Φ T ≤
      Φ 0 + (gammaAlpha α) ^ 2 * ∑ t ∈ Finset.range T, ‖w t‖ ^ 2 := by
    induction T with
    | zero => simp [lqRandAccumCost_zero, hΦ0]
    | succ T ih =>
      rw [lqRandAccumCost_succ, Finset.sum_range_succ, mul_add]
      have hstep := lqRandTrajPMF_potential_step hα hmod hs hmA hmB hmM w T
      dsimp only at hstep; linarith
  linarith [hΦ_nonneg T]

end ClosedLoopSignLaw

/-! ### Concrete `Fin 2` witness and two Section 6 boundary counterexamples -/

section WitnessAndCounterexamples

/-- Concrete `Fin 2` pure-state Section 6 model with `90°` rotation `A`, swap matrix `B`, and
state-only quadratic cost `M = diag(I₂, 0)`. -/
noncomputable def witnessPureStateModelFin2 : LQModel (Fin 2) (Fin 2) where
  A := !![0, -1; 1, 0]
  B := !![0, 1; 1, 0]
  M := Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) +
    Matrix.SymmFrobenius.symmSingle (.inl 1) (.inl 1)

private lemma witnessPureState_A_norm (x : EuclideanSpace ℝ (Fin 2)) :
    ‖eucMulVec witnessPureStateModelFin2.A x‖ = 1 * ‖x‖ := by
  rw [one_mul, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, eucMulVec_apply,
    witnessPureStateModelFin2, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma witnessPureState_B_norm (u : EuclideanSpace ℝ (Fin 2)) :
    ‖eucMulVec witnessPureStateModelFin2.B u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, eucMulVec_apply,
    witnessPureStateModelFin2, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma witnessPureState_BBt (y : EuclideanSpace ℝ (Fin 2)) :
    eucMulVec witnessPureStateModelFin2.B (eucMulVec witnessPureStateModelFin2.Bᵀ y) = y := by
  ext i; fin_cases i <;>
    simp [eucMulVec_apply, witnessPureStateModelFin2, Matrix.mulVec, dotProduct]

private lemma witnessPureState_M_eval (x u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ witnessPureStateModelFin2.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
      ‖x‖ ^ 2 := by
  simp only [witnessPureStateModelFin2, inner_add_left,
    Matrix.SymmFrobenius.inner_symmSingle_self_left,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring

private lemma witnessPureState_ok : IsPureStateMAlphaModel 1 witnessPureStateModelFin2 := by
  refine ⟨⟨fun x ↦ by rw [witnessPureState_A_norm, one_mul, one_pow, one_mul],
    witnessPureState_B_norm, fun x ↦ ⟨-eucMulVec witnessPureStateModelFin2.Bᵀ
      (eucMulVec witnessPureStateModelFin2.A x), fun ζ ↦ ?_⟩⟩,
    (ProperCone.psdCone _).add_mem (ProperCone.symmSingle_self_mem_psdCone _)
      (ProperCone.symmSingle_self_mem_psdCone _),
    fun x u ↦ by rw [witnessPureState_M_eval, witnessPureState_M_eval], witnessPureState_BBt⟩
  rw [witnessPureState_M_eval, eucMulVec_neg, witnessPureState_BBt, add_neg_cancel, zero_sub,
    norm_neg]
  have hγ := one_lt_gammaAlpha zero_lt_one
  nlinarith [mul_nonneg (show 0 ≤ (gammaAlpha 1) ^ 2 - 1 by nlinarith) (sq_nonneg ‖ζ‖)]

/-- **Concrete `Fin 2` Section 6 witness**: verifies `IsPureStateMAlphaModel 1`, nontriviality
`mod ≠ negInputModel mod`, sharp Bellman equality `lqBellmanStep = lqBellmanVal` and
`lqBellmanRHS = lqBellmanVal`, and the closed-loop gain bound
`pureStateSignLaw_gainBound` simultaneously on `mod` and `negInputModel mod`. -/
theorem witnessPureStateSection6_exists :
    ∃ mod : LQModel (Fin 2) (Fin 2),
      let _ := Classical.decEq (LQModel (Fin 2) (Fin 2))
      let F : Finset (LQModel (Fin 2) (Fin 2)) := insert mod {negInputModel mod}
      IsPureStateMAlphaModel 1 mod ∧
      mod ≠ negInputModel mod ∧
      (∀ Z x u,
        lqBellmanStep (explicitConeQ F 1) Z x u =
          (lqBellmanVal (explicitConeQ F 1) Z x u : EReal)) ∧
      (∀ Z x u,
        lqBellmanRHS (explicitConeQ F 1) Z x u =
          (lqBellmanVal (explicitConeQ F 1) Z x u : EReal)) ∧
      (∀ m' ∈ ({mod, negInputModel mod} : Set (LQModel (Fin 2) (Fin 2))),
        ∀ (w : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ),
          lqRandAccumCost m' (pureStateSignLaw mod) w T ≤
            (gammaAlpha 1) ^ 2 * ∑ t ∈ Finset.range T, ‖w t‖ ^ 2) := by
  let _ := Classical.decEq (LQModel (Fin 2) (Fin 2))
  refine ⟨witnessPureStateModelFin2, witnessPureState_ok, fun heq ↦ by
      have hB := congrArg (fun m : LQModel (Fin 2) (Fin 2) ↦ m.B 0 1) heq
      norm_num [witnessPureStateModelFin2, negInputModel] at hB,
    explicitSignCone_bellmanStep_eq zero_lt_one witnessPureState_ok
      (fun x ↦ witnessPureState_M_eval x 0) witnessPureState_A_norm,
    explicitSignCone_bellmanRHS_eq zero_lt_one witnessPureState_ok
      (fun x ↦ witnessPureState_M_eval x 0) witnessPureState_A_norm,
    pureStateSignLaw_gainBound zero_lt_one witnessPureState_ok⟩

private lemma eucMulVec_one_fin1 (v : EuclideanSpace ℝ (Fin 1)) :
    eucMulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) v = v := by
  ext i; fin_cases i; simp [eucMulVec_apply]

private lemma eucMulVec_neg_one_fin1 (v : EuclideanSpace ℝ (Fin 1)) :
    eucMulVec (-1 : Matrix (Fin 1) (Fin 1) ℝ) v = -v := by
  ext i; fin_cases i; simp [eucMulVec_apply, Matrix.neg_mulVec]

/-- **Counterexample 1 (`M` with full input cost `(gammaAlpha 1)^2 I`)**: constructs `α = 1` on
`Fin 1` with `A = 1`, `B = 1`, `M = (gammaAlpha 1)^2 • symmSingle (.inr 0) (.inr 0)`. Both `mod`
and `negInputModel mod` lie in `ℳ_1`, `M ⪰ 0`, `Bᵀ B = 1`, `B Bᵀ = 1`, yet `Q_0` loses coercivity
in `u` (`Q_{0,uu} = 0`), causing `lqBellmanStep (explicitConeQ {mod} 1) 0 !₂[1] 0 = ⊤`. -/
theorem counterexample_section6_unbounded_input_cost :
    let mod : LQModel (Fin 1) (Fin 1) :=
      { A := 1
        B := 1
        M := (gammaAlpha 1) ^ 2 • Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0) }
    let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    IsMAlphaModel 1 mod ∧
      IsMAlphaModel 1 (negInputModel mod) ∧
      mod.M ∈ ProperCone.psdCone (Fin 1 ⊕ Fin 1) ∧
      mod.Bᵀ * mod.B = 1 ∧
      mod.B * mod.Bᵀ = 1 ∧
      lqBellmanStep (explicitConeQ {mod} 1) 0 x₀ 0 = ⊤ ∧
      (lqBellmanVal (explicitConeQ {mod} 1) 0 x₀ 0 : EReal) <
        lqBellmanStep (explicitConeQ {mod} 1) 0 x₀ 0 := by
  intro mod x₀
  have hγ : 1 < gammaAlpha 1 := one_lt_gammaAlpha zero_lt_one
  have hγ0 : gammaAlpha 1 ≠ 0 := by linarith
  have hA1 : ∀ w, eucMulVec mod.A w = w := eucMulVec_one_fin1
  have hB1 : ∀ w, eucMulVec mod.B w = w := eucMulVec_one_fin1
  have hBn : ∀ u, ‖eucMulVec mod.B u‖ ^ 2 = ‖u‖ ^ 2 := fun u ↦ by rw [hB1]
  have hM_eval : ∀ x u : EuclideanSpace ℝ (Fin 1),
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
        (gammaAlpha 1) ^ 2 * ‖u‖ ^ 2 := fun x u ↦ by
    simp only [mod, inner_smul_left, RCLike.conj_to_real, EuclideanSpace.real_norm_sq_eq,
      Matrix.SymmFrobenius.inner_symmSingle_self_left, Finset.univ_unique, Fin.default_eq_zero,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inr, Finset.sum_singleton]
    ring
  have hMα : IsMAlphaModel 1 mod := by
    refine ⟨fun x ↦ by rw [hA1, one_pow, one_mul], hBn, fun x ↦ ?_⟩
    let c : ℝ := -(1 / (gammaAlpha 1) ^ 2); refine ⟨c • x, fun ζ ↦ ?_⟩
    have hquad := quad_sup_zeta_le hγ (eucMulVec mod.A x + eucMulVec mod.B (c • x)) ζ
    have hsum : eucMulVec mod.A x + eucMulVec mod.B (c • x) = (1 + c) • x := by
      rw [hA1, hB1]; module
    rw [hsum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hquad
    rw [hsum, hM_eval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hden : (gammaAlpha 1) ^ 2 - 1 ≠ 0 := by nlinarith
    have hcoeff : (gammaAlpha 1) ^ 2 * c ^ 2 + (1 / (1 - 1 / (gammaAlpha 1) ^ 2)) * (1 + c) ^ 2 =
        1 := by simp only [c]; field_simp [hγ0, hden]; ring
    nlinarith [sq_nonneg ‖x‖]
  have hM_neg : IsMAlphaModel 1 (negInputModel mod) :=
    isMAlphaModel_negInputModel_of_even hMα fun x u ↦ by rw [hM_eval, hM_eval, norm_neg]
  have hM_psd : mod.M ∈ ProperCone.psdCone (Fin 1 ⊕ Fin 1) :=
    (ProperCone.psdCone _).smul_mem (ProperCone.symmSingle_self_mem_psdCone _) (sq_nonneg _)
  have htop : lqBellmanStep (explicitConeQ {mod} 1) 0 x₀ 0 = ⊤ := by
    rw [EReal.eq_top_iff_forall_lt]; intro y
    have hQ0_mem := mem_explicitConeQ_of_gen (Finset.mem_singleton_self mod) (α := 1)
      (Or.inr (Or.inr (Or.inr rfl)))
    have hγ1 : gammaAlpha 1 = 1 + Real.sqrt 2 := by rw [gammaAlpha_def]; norm_num
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hratio : ((gammaAlpha 1) ^ 2 + 1) / (1 - 1 / (gammaAlpha 1) ^ 2) - (gammaAlpha 1) ^ 2 =
        1 + Real.sqrt 2 := by
      rw [div_eq_mul_one_div, show 1 / (1 - 1 / (gammaAlpha 1) ^ 2) = (1 + Real.sqrt 2) / 2 by
        rw [one_sub_inv_gammaAlpha_sq zero_lt_one, hγ1]; field_simp,
        show (gammaAlpha 1) ^ 2 = 3 + 2 * Real.sqrt 2 by rw [hγ1]; linear_combination hsq2]
      linear_combination hsq2
    let t : ℝ := max 1 (|y| + (gammaAlpha 1) ^ 2 + 1); let ζ := t • x₀
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht2 : |y| + (gammaAlpha 1) ^ 2 + 1 ≤ t := le_max_right _ _
    have hrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2; have ht_sq : t ≤ t ^ 2 := by nlinarith
    rw [lqBellmanStep_apply]
    refine lt_of_lt_of_le (b := ((y + 1 : ℝ) : EReal))
      (EReal.coe_lt_coe_iff.mpr (by linarith [le_abs_self y]))
      (le_iSup_of_le ζ (le_iInf fun ν ↦ EReal.coe_le_coe_iff.mpr ?_))
    have hle := le_csSup (bddAbove_lqBellmanDist_image (isCompact_explicitConeQ {mod} 1)
      (0 + Matrix.SymmFrobenius.outerSelf (sumTripleLp x₀ 0 ζ)) ζ ν) ⟨_, hQ0_mem, rfl⟩
    rw [← lqBellmanDistVal_apply] at hle; refine le_trans ?_ hle
    have hx₀1 : ‖x₀‖ ^ 2 = 1 := by simp [x₀, EuclideanSpace.real_norm_sq_eq]
    have hQ0 : ∀ v : EuclideanSpace ℝ (Fin 1),
        inner ℝ (explicitQZero mod 1) (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)) =
          ((gammaAlpha 1) ^ 2 + 1) / (1 - 1 / (gammaAlpha 1) ^ 2) * t ^ 2 := fun v ↦ by
      rw [inner_explicitQZero_outerSelf mod 1 hBn, hM_eval, hA1, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hx₀1, mul_one]; ring
    have hS0 : inner ℝ (explicitSZero mod 1)
        (0 + Matrix.SymmFrobenius.outerSelf (sumTripleLp x₀ 0 ζ)) =
        -(gammaAlpha 1) ^ 2 * (1 - t) ^ 2 := by
      rw [zero_add, inner_explicitSZero_outerSelf mod 1 hBn, hM_eval, hA1,
        show x₀ - ζ = (1 - t) • x₀ by ext i; fin_cases i; simp [x₀, ζ], norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hx₀1]; simp
    change y + 1 ≤ inner ℝ (explicitSZero mod 1)
        (0 + Matrix.SymmFrobenius.outerSelf (sumTripleLp x₀ 0 ζ)) +
        pmfFinExpect ν (fun v ↦ inner ℝ (explicitQZero mod 1)
          (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)))
    simp_rw [hQ0]; rw [pmfFinExpect_const, hS0, show -(gammaAlpha 1) ^ 2 * (1 - t) ^ 2 +
        ((gammaAlpha 1) ^ 2 + 1) / (1 - 1 / (gammaAlpha 1) ^ 2) * t ^ 2 =
        (1 + Real.sqrt 2) * t ^ 2 + 2 * (gammaAlpha 1) ^ 2 * t - (gammaAlpha 1) ^ 2 by
      linear_combination t ^ 2 * hratio]
    nlinarith [le_abs_self y]
  exact ⟨hMα, hM_neg, hM_psd, by simp [mod], by simp [mod], htop,
    by rw [htop]; exact EReal.coe_lt_top _⟩

/-- **Counterexample 2 (two distinct state transition matrices `A₁ = 1`, `A₂ = -1`)**: constructs
two pure-state Section 6 models `mod₁, mod₂` at `α = 1` on `Fin 1` both satisfying
`IsPureStateMAlphaModel 1`, yet `explicitConeQ {mod₁, mod₂} 1` strictly violates the Bellman
inequality at `(Z, x, u) = (0, 0, !₂[1])`:
`lqBellmanVal ... = (1 + √2) / 2 < 1 + (1 + √2) / 2 ≤ lqBellmanStep ...`. -/
theorem counterexample_section6_two_state_matrices :
    let _ := Classical.decEq (LQModel (Fin 1) (Fin 1))
    let M0 : Matrix.SymmFrobenius (Fin 1 ⊕ Fin 1) :=
      Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0)
    let mod₁ : LQModel (Fin 1) (Fin 1) := { A := 1, B := 1, M := M0 }
    let mod₂ : LQModel (Fin 1) (Fin 1) := { A := -1, B := 1, M := M0 }
    let F : Finset (LQModel (Fin 1) (Fin 1)) := insert mod₁ {mod₂}
    let u₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    IsPureStateMAlphaModel 1 mod₁ ∧
      IsPureStateMAlphaModel 1 mod₂ ∧
      (lqBellmanVal (explicitConeQ F 1) 0 0 u₀ : EReal) <
        lqBellmanStep (explicitConeQ F 1) 0 0 u₀ := by
  intro _ M0 mod₁ mod₂ F u₀
  have hγ : 1 < gammaAlpha 1 := one_lt_gammaAlpha zero_lt_one
  have hγ2 : 1 ≤ (gammaAlpha 1) ^ 2 := by nlinarith
  have hinv_pos : 0 < 1 / (1 - 1 / (gammaAlpha 1) ^ 2) :=
    div_pos zero_lt_one (one_sub_inv_gammaAlpha_sq_pos zero_lt_one)
  have hM_eval : ∀ x u : EuclideanSpace ℝ (Fin 1),
      inner ℝ M0 (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) = ‖x‖ ^ 2 := fun x u ↦ by
    simp only [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, M0, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl]; ring
  have hM_psd : M0 ∈ ProperCone.psdCone (Fin 1 ⊕ Fin 1) :=
    ProperCone.symmSingle_self_mem_psdCone ((.inl 0) : Fin 1 ⊕ Fin 1)
  have hok_pm : ∀ (A : Matrix (Fin 1) (Fin 1) ℝ) (k : ℝ),
      (∀ x : EuclideanSpace ℝ (Fin 1), eucMulVec A x = k • x) → k ^ 2 = 1 →
      IsPureStateMAlphaModel 1 { A := A, B := 1, M := M0 } := fun A k hA hk ↦ by
    refine ⟨⟨fun x ↦ by rw [hA, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hk, one_pow,
        one_mul], fun u ↦ by rw [eucMulVec_one_fin1], fun x ↦ ⟨-(k • x), fun ζ ↦ ?_⟩⟩,
      hM_psd, fun x u ↦ by dsimp only; rw [hM_eval, hM_eval],
      fun y ↦ by dsimp only; rw [Matrix.transpose_one, eucMulVec_one_fin1, eucMulVec_one_fin1]⟩
    dsimp only; rw [hM_eval, hA, eucMulVec_one_fin1, add_neg_cancel, zero_sub, norm_neg]
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ2) (sq_nonneg ‖ζ‖)]
  have hok₁ : IsPureStateMAlphaModel 1 mod₁ :=
    hok_pm 1 1 (fun x ↦ by rw [eucMulVec_one_fin1, one_smul]) (by norm_num)
  have hok₂ : IsPureStateMAlphaModel 1 mod₂ :=
    hok_pm (-1) (-1) (fun x ↦ by rw [eucMulVec_neg_one_fin1, neg_one_smul]) (by norm_num)
  set inv1 : ℝ := 1 / (1 - 1 / (gammaAlpha 1) ^ 2)
  have hu1 : ‖u₀‖ ^ 2 = 1 := by simp [u₀, EuclideanSpace.real_norm_sq_eq]
  have hval_le : lqBellmanVal (explicitConeQ F 1) 0 0 u₀ ≤ inv1 := by
    rw [lqBellmanVal_le_iff (explicitConeQ_nonempty (F := F) ⟨mod₁, Finset.mem_insert_self _ _⟩ 1)
      (isCompact_explicitConeQ F 1)]
    intro p (hp : p ∈ convexHull ℝ (explicitGenerators F 1 : Set (LQBellmanPair (Fin 1) (Fin 1))))
    refine convexHull_min (t := {q : LQBellmanPair (Fin 1) (Fin 1) |
        inner ℝ q.fst 0 + inner ℝ q.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp 0 u₀)) ≤
          inv1}) ?_ ?_ hp
    · intro g hg; rw [Finset.mem_coe, mem_explicitGenerators_iff] at hg
      obtain ⟨mod', hmod', hg'⟩ := hg
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmod'
      have hM' : ∀ x u, inner ℝ mod'.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) = ‖x‖ ^ 2 :=
        by rcases hmod' with rfl | rfl <;> exact hM_eval
      have hB' : ∀ u, ‖eucMulVec mod'.B u‖ ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
        rcases hmod' with rfl | rfl <;> simp only [mod₁, mod₂] <;> rw [eucMulVec_one_fin1]
      dsimp only [Set.mem_ofPred_eq]; rcases hg' with rfl | rfl | rfl | rfl
      · simp [lqModelBellmanPair_def, hinv_pos.le]
      · rw [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, zero_add,
          inner_explicitQPlus_outerSelf, hM', norm_zero, zero_pow two_ne_zero, eucMulVec_zero,
          zero_add, zero_add, hB', hu1, mul_one]
      · rw [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, zero_add,
          inner_explicitQMinus_outerSelf, hM', norm_zero, zero_pow two_ne_zero, eucMulVec_zero,
          zero_add, zero_sub, norm_neg, hB', hu1, mul_one]
      · rw [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, zero_add,
          inner_explicitQZero_outerSelf mod' 1 hB', hM', norm_zero, zero_pow two_ne_zero,
          eucMulVec_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, hu1, mul_one]
        linarith [sq_nonneg (gammaAlpha 1)]
    · intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, WithLp.add_snd, WithLp.smul_snd, inner_zero_right, zero_add,
        inner_add_left, inner_smul_left, RCLike.conj_to_real] at ha hb ⊢; nlinarith
  let pMid : LQBellmanPair (Fin 1) (Fin 1) :=
    (1 / 2 : ℝ) • WithLp.toLp 2 (explicitSPlus mod₁ 1, explicitQPlus mod₁ 1) +
      (1 / 2 : ℝ) • WithLp.toLp 2 (explicitSPlus mod₂ 1, explicitQPlus mod₂ 1)
  have hpMid_mem : pMid ∈ explicitConeQ F 1 := (convex_explicitConeQ F 1)
    (mem_explicitConeQ_of_gen (F := F) (Finset.mem_insert_self mod₁ _) (α := 1)
      (Or.inr (Or.inl rfl)))
    (mem_explicitConeQ_of_gen (F := F) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (α := 1) (Or.inr (Or.inl rfl))) (by norm_num) (by norm_num) (by norm_num)
  have hstep_ge : ((1 + inv1 : ℝ) : EReal) ≤ lqBellmanStep (explicitConeQ F 1) 0 0 u₀ := by
    rw [lqBellmanStep_apply]
    refine le_iSup_of_le u₀ (le_iInf fun ν ↦ EReal.coe_le_coe_iff.mpr ?_)
    have hle := le_csSup (bddAbove_lqBellmanDist_image (isCompact_explicitConeQ F 1)
        (0 + Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 u₀ u₀)) u₀ ν) ⟨pMid, hpMid_mem, rfl⟩
    rw [← lqBellmanDistVal_apply] at hle; refine le_trans ?_ hle
    have hfst :
        inner ℝ pMid.fst (0 + Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 u₀ u₀)) = 0 := by
      simp only [pMid, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst, zero_add, inner_add_left,
        inner_smul_left, RCLike.conj_to_real, inner_explicitSPlus_outerSelf,
        show mod₁.M = M0 from rfl, show mod₂.M = M0 from rfl, hM_eval, norm_zero,
        zero_pow two_ne_zero, eucMulVec_zero, show mod₁.B = 1 from rfl,
        show mod₂.B = 1 from rfl, eucMulVec_one_fin1, zero_add, sub_self, mul_zero]
    have hsnd : ∀ v : EuclideanSpace ℝ (Fin 1),
        1 + inv1 ≤ inner ℝ pMid.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp u₀ v)) := fun v ↦ by
      simp only [pMid, WithLp.add_snd, WithLp.smul_snd, WithLp.toLp_snd, inner_add_left,
        inner_smul_left, RCLike.conj_to_real, inner_explicitQPlus_outerSelf,
        show mod₁.M = M0 from rfl, show mod₂.M = M0 from rfl, hM_eval, hu1,
        show mod₁.A = 1 from rfl, show mod₂.A = -1 from rfl, show mod₁.B = 1 from rfl,
        show mod₂.B = 1 from rfl, eucMulVec_one_fin1, eucMulVec_neg_one_fin1]
      have hpar := parallelogram_law_with_norm ℝ u₀ v
      rw [hu1] at hpar; rw [show -u₀ + v = -(u₀ - v) by abel, norm_neg]
      rw [show (1 / 2 : ℝ) * (1 + inv1 * ‖u₀ + v‖ ^ 2) + (1 / 2 : ℝ) * (1 + inv1 * ‖u₀ - v‖ ^ 2) =
        1 + inv1 * (1 + ‖v‖ ^ 2) by linear_combination (1 / 2 : ℝ) * inv1 * hpar]
      nlinarith [sq_nonneg ‖v‖]
    change 1 + inv1 ≤ inner ℝ pMid.fst (0 + Matrix.SymmFrobenius.outerSelf (sumTripleLp 0 u₀ u₀)) +
      pmfFinExpect ν (fun v ↦ inner ℝ pMid.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp u₀ v)))
    rw [hfst, zero_add, ← pmfFinExpect_const ν (1 + inv1)]; exact pmfFinExpect_real_le ν hsnd
  exact ⟨hok₁, hok₂, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hval_le)
    (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hstep_ge)⟩

end WitnessAndCounterexamples

end Papers.arxiv_2511_22758
