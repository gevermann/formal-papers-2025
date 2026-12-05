module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mordechay Buzaglo, Nicolò Pollini,
   "First-order equivalent static loads for dynamic response structural optimization",
   arXiv:2508.07222v1, https://arxiv.org/abs/2508.07222v1, DOI:
   https://doi.org/10.1016/j.compstruc.2025.108071. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07222.DirectSensitivity
public import Papers.arxiv_2508_07222.Optimality
public import Papers.arxiv_2508_07222.ShearFrameBenchmark
public import Papers.arxiv_2508_07222.TrussElements

/-!
# Section 5.3 13-Bar Planar Truss Benchmark and F-ESL Optimality

Formalization under standard Lean axioms of the 13-bar planar steel truss dynamic response
optimization program $(\mathcal{P}^3_D)$ and its first-order equivalent static loads (F-ESL)
static sub-program $(\mathcal{P}^3_{S,W})$ from Section 5.3 of Mordechay Buzaglo and Nicolò Pollini,
*First-order equivalent static loads for dynamic response structural optimization*
(`arXiv:2508.07222v1`, `manuscript.tex`).

## Main declarations

- **Time window, Newmark-$\beta$ rollout, and Direct Sensitivity**: `TrussWindow`,
  `card_trussWindow`, `trussNewmarkDispl`, `trussNewmarkDispl_def`, `trussNewmarkVel`,
  `trussNewmarkVel_def`, `trussNewmarkAccel`, `trussNewmarkAccel_def`,
  `trussDefaultNewmarkDispl`, `trussDefaultNewmarkDispl_def`,
  `isDynamicEquilibrium_trussNewmark_succ`, `contDiffAt_trussNewmarkDispl`,
  `differentiableAt_trussNewmarkDispl`, `fderiv_trussNewmarkDispl_eq_directSens`.
- **Programs $(\mathcal{P}^3_D)$ and $(\mathcal{P}^3_{S,W})$, constraint count, and guards**:
  `trussDynProgram`, `trussDynProgram_def`, `trussFeslProgram`, `trussFeslProgram_def`,
  `trussDefaultDynProgram`, `trussDefaultDynProgram_def`, `trussDefaultFeslProgram`,
  `trussDefaultFeslProgram_def`, `trussDefault_constraint_card_eq`,
  `trussBarBucklingStress_pos_of_boxFeasible`,
  `trussBarDeformedLength_ne_zero_of_stressCon_nonpos`.
- **KKT / LICQ equivalences, F-ESL optimality, and non-vacuity witnesses**:
  `trussFeslProgram_isKKTPoint_iff`, `trussFeslProgram_hasLICQ_iff`,
  `existsUnique_trussDynKKT_of_isLocalMinOn_fesl`, `trussDefaultFeslProgram_isKKTPoint_iff`,
  `trussDefaultFeslProgram_hasLICQ_iff`, `existsUnique_trussDefaultDynKKT_of_isLocalMinOn_fesl`,
  `trussInitialDesign_exists_pos_loadScale_feasible_hasLICQ`,
  `trussDefault_exists_pos_loadScale_localMin_feasible_hasLICQ`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2508.07222v1`), Section 5.3
(`\label{subsec:thirdex}`,
and the `52,052` stress and buckling constraints on `s_t = 1500, n_t = 2500`).
-/

public section

namespace Papers.arxiv_2508_07222

open Optimization Filter Matrix Set
open scoped Topology BigOperators ContDiff

/-! ### 1. Shared Rollout and Box-Constraint LICQ Helpers -/

section SharedHelpers

private lemma newmarkRollout_eq_of_pointwise {E F ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ) (p : ℕ → E → (ν → ℝ))
    (a₀ : E → (ν → ℝ)) (x : E) (M' C' K' : F → Matrix ν ν ℝ) (p' : ℕ → F → (ν → ℝ))
    (a₀' : F → (ν → ℝ)) (y : F) (hM : M x = M' y) (hC : C x = C' y) (hK : K x = K' y)
    (hp : ∀ m, p m x = p' m y) (ha₀ : a₀ x = a₀' y) (k : ℕ) :
    newmarkRollout scheme M C K p a₀ k x = newmarkRollout scheme M' C' K' p' a₀' k y := by
  induction k with
  | zero => simp [ha₀]
  | succ k ih =>
    simp only [newmarkRollout_succ, newmarkStep_def, ih, hM, hC, hK, hp]

private lemma newmarkDispl_eq_of_pointwise {E F ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ) (p : ℕ → E → (ν → ℝ))
    (a₀ : E → (ν → ℝ)) (x : E) (M' C' K' : F → Matrix ν ν ℝ) (p' : ℕ → F → (ν → ℝ))
    (a₀' : F → (ν → ℝ)) (y : F) (hM : M x = M' y) (hC : C x = C' y) (hK : K x = K' y)
    (hp : ∀ m, p m x = p' m y) (ha₀ : a₀ x = a₀' y) (k : ℕ) :
    newmarkDispl scheme M C K p a₀ k x = newmarkDispl scheme M' C' K' p' a₀' k y := by
  rw [newmarkDispl_def, newmarkDispl_def]
  exact congrArg Prod.fst
    (newmarkRollout_eq_of_pointwise scheme M C K p a₀ x M' C' K' p' a₀' y hM hC hK hp ha₀ k)

private lemma newmarkDispl_zero_of_zero_load {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ) (p : ℕ → E → (ν → ℝ))
    (a₀ : E → (ν → ℝ)) (x : E) (hp : ∀ m, p m x = 0) (ha₀ : a₀ x = 0) (k : ℕ) :
    newmarkDispl scheme M C K p a₀ k x = 0 := by
  have hroll : ∀ m, newmarkRollout scheme M C K p a₀ m x = (0, 0, 0) := by
    intro m
    induction m with
    | zero => simp [ha₀]
    | succ m ih =>
      simp [newmarkRollout_succ, newmarkStep_def, ih, hp,
        GeneralizedAlphaScheme.displPred_apply, GeneralizedAlphaScheme.velPred_apply,
        GeneralizedAlphaScheme.displUpdate_apply, GeneralizedAlphaScheme.velUpdate_apply]
  rw [newmarkDispl_def]
  exact congrArg Prod.fst (hroll k)

private lemma newmarkDispl_zero_and_continuousAt {ν : Type*} [Fintype ν] [DecidableEq ν]
    {dt : ℝ} (hdt : 0 < dt) {M₀ C₀ K₀ : Matrix ν ν ℝ} (hM : M₀.PosDef) (hC : C₀.PosSemidef)
    (hK : K₀.PosSemidef) (p : ℕ → ℝ → (ν → ℝ)) (hp₀ : ∀ m, p m 0 = 0)
    (hp_cd : ∀ m, ContDiffAt ℝ ⊤ (p m) 0) (k : ℕ) :
    newmarkDispl (averageAccelerationScheme dt) (fun _ ↦ M₀) (fun _ ↦ C₀) (fun _ ↦ K₀) p 0 k 0 =
        0 ∧
      ContinuousAt (newmarkDispl (averageAccelerationScheme dt) (fun _ ↦ M₀) (fun _ ↦ C₀)
        (fun _ ↦ K₀) p 0 k) 0 := by
  have hunit := (averageAccelerationScheme dt).isUnit_accelEffectiveMatrix
    (GeneralizedAlphaScheme.isAdmissible_averageAccelerationScheme hdt) hM hC hK
  exact ⟨newmarkDispl_zero_of_zero_load _ _ _ _ p 0 0 hp₀ rfl k,
    (contDiffAt_newmarkRollout (averageAccelerationScheme dt) (M := fun _ ↦ M₀)
      (C := fun _ ↦ C₀) (K := fun _ ↦ K₀) (p := p) (a₀ := 0)
      ((isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiffAt_const)
      ((isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiffAt_const)
      ((isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiffAt_const) hp_cd contDiffAt_const
      hunit k).1.continuousAt⟩

private lemma hasLICQ_responseProgram_of_strict_ineq {ι κ ν μIneq : Type*} [Fintype ι]
    (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) {x : EuclideanSpace ℝ ι}
    (hg : ∀ m, g m x (fun k ↦ resp k x) < 0)
    (hbox : ∀ i, xMin i < x i ∨ x i < xMax i) :
    (responseProgram xMin xMax fc g resp).HasLICQ x := by
  classical
  let P := responseProgram xMin xMax fc g resp
  have hnot_inl : ∀ m, P.ineqCon (Sum.inl m) x ≠ 0 := fun m h ↦ by
    have hm : g m x (fun k ↦ resp k x) = 0 :=
      neg_eq_zero.mp (by simpa [P] using h)
    exact (hg m).ne hm
  have hnot_both : ∀ i,
      ¬ (P.ineqCon (Sum.inr (Sum.inl i)) x = 0 ∧
        P.ineqCon (Sum.inr (Sum.inr i)) x = 0) := by
    rintro i ⟨h1, h2⟩
    simp only [P, responseProgram_ineqCon_lower, responseProgram_ineqCon_upper,
      sub_eq_zero] at h1 h2
    rcases hbox i with h | h <;> linarith
  let toBox : Empty ⊕ {j : μIneq ⊕ (ι ⊕ ι) // P.ineqCon j x = 0} → ι := fun s ↦
    match s with
    | Sum.inl i => isEmptyElim i
    | Sum.inr ⟨Sum.inl m, hm⟩ => absurd hm (hnot_inl m)
    | Sum.inr ⟨Sum.inr (Sum.inl i), _⟩ => i
    | Sum.inr ⟨Sum.inr (Sum.inr i), _⟩ => i
  have hinj : Function.Injective toBox := by
    rintro (i | ⟨m | (i | i), hm⟩) (j | ⟨m' | (j | j), hm'⟩) heq
    all_goals first
      | exact isEmptyElim i | exact isEmptyElim j
      | exact absurd hm (hnot_inl m) | exact absurd hm' (hnot_inl m')
      | (subst heq; first | rfl | exact absurd ⟨hm, hm'⟩ (hnot_both _) |
          exact absurd ⟨hm', hm⟩ (hnot_both _))
  let ε : ι → ℝ := fun i ↦ if xMin i < x i then -1 else 1
  have hε_ne : ∀ i, ε i ≠ 0 := fun i ↦ by dsimp only [ε]; split_ifs <;> norm_num
  have hbasis : LinearIndependent ℝ
      (fun i : ι ↦
        ε i • (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (EuclideanSpace ℝ ι))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hk := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ ι) ↦
      L (EuclideanSpace.single k 1)) hc
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, zero_apply] at hk
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    exact (mul_eq_zero.mp hk).resolve_right (hε_ne k)
  have hcomp : Sum.elim (fun i : Empty ↦ fderiv ℝ (P.eqCon i) x)
      (fun j : {j : μIneq ⊕ (ι ⊕ ι) // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x) =
      (fun i : ι ↦
        ε i • (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (EuclideanSpace ℝ ι))) ∘
        toBox := by
    funext s
    rcases s with i | ⟨m | (i | i), hm⟩
    · exact isEmptyElim i
    · exact absurd hm (hnot_inl m)
    · simp only [P, responseProgram_ineqCon_lower, sub_eq_zero] at hm
      have hε : ε i = 1 := ite_eq_right_iff.mpr (fun h ↦ by linarith)
      have heq : P.ineqCon (Sum.inr (Sum.inl i)) =
          fun y : EuclideanSpace ℝ ι ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) y - xMin i :=
        funext fun y ↦ responseProgram_ineqCon_lower xMin xMax fc g resp i y
      dsimp only [Function.comp_def, toBox]
      rw [Sum.elim_inr, heq,
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (xMin i)).fderiv, hε, one_smul]
    · simp only [P, responseProgram_ineqCon_upper, sub_eq_zero] at hm
      have hlt : xMin i < x i := (hbox i).resolve_right (by linarith)
      have hε : ε i = -1 := ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)
      have heq : P.ineqCon (Sum.inr (Sum.inr i)) =
          fun y : EuclideanSpace ℝ ι ↦ xMax i - (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
        funext fun y ↦ responseProgram_ineqCon_upper xMin xMax fc g resp i y
      dsimp only [Function.comp_def, toBox]
      rw [Sum.elim_inr, heq,
        ((hasFDerivAt_const (xMax i) x).fun_sub
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).fderiv, zero_sub, hε, neg_one_smul]
  rw [NonlinearProgram.hasLICQ_iff, hcomp]
  exact hbasis.comp toBox hinj

end SharedHelpers

/-! ### 2. Section 5.3 13-Bar Truss Programs $(\mathcal{P}^3_D)$ and $(\mathcal{P}^3_{S,W})$ -/

section TrussBenchmarks

/-- Discrete evaluation time-step window $k \in \{s_t, \dots, n_t\}$ inside `[0, n_t]` for
Section 5.3. -/
abbrev TrussWindow (s_t n_t : ℕ) : Type := {k : Fin (n_t + 1) // s_t ≤ k.1}

private def trussWindowEquivFin (s_t n_t : ℕ) : TrussWindow s_t n_t ≃ Fin (n_t + 1 - s_t) where
  toFun k := ⟨k.1.1 - s_t, by omega⟩
  invFun j := ⟨⟨s_t + j.1, by omega⟩, Nat.le_add_right s_t j.1⟩
  left_inv k := Subtype.ext (Fin.ext (Nat.add_sub_of_le k.2))
  right_inv j := Fin.ext (Nat.add_sub_cancel_left s_t j.1)

/-- Exact cardinality `n_t + 1 - s_t` of `TrussWindow s_t n_t`. -/
theorem card_trussWindow (s_t n_t : ℕ) : Fintype.card (TrussWindow s_t n_t) = n_t + 1 - s_t := by
  rw [Fintype.card_congr (trussWindowEquivFin s_t n_t), Fintype.card_fin]

/-- Undamped Newmark-$\beta$ (`averageAccelerationScheme dt`) displacement trajectory
$\mathbf{u}_h^l(\mathbf{x})$ for the 13-bar planar Euler–Bernoulli truss under load case `l`
scaled by `loadScale`. -/
noncomputable def trussNewmarkDispl (E ρ dt loadScale : ℝ) (l : Fin 2) (h : ℕ)
    (x : EuclideanSpace ℝ (Fin 7)) : Fin 15 → ℝ :=
  newmarkDispl (averageAccelerationScheme dt) (trussGlobalMass ρ) (fun _ ↦ 0)
    (trussGlobalStiffness E) (fun m _ ↦ loadScale • trussGlobalLoadVec l (m * dt)) 0 h x

/-- Definitional unfolding of `trussNewmarkDispl`. -/
theorem trussNewmarkDispl_def (E ρ dt loadScale : ℝ) (l : Fin 2) :
    trussNewmarkDispl E ρ dt loadScale l = fun h x ↦
      newmarkDispl (averageAccelerationScheme dt) (trussGlobalMass ρ) (fun _ ↦ 0)
        (trussGlobalStiffness E) (fun m _ ↦ loadScale • trussGlobalLoadVec l (m * dt)) 0 h x := by
  unfold trussNewmarkDispl; rfl

/-- Undamped Newmark-$\beta$ (`averageAccelerationScheme dt`) velocity trajectory
$\dot{\mathbf{u}}_h^l$. -/
noncomputable def trussNewmarkVel (E ρ dt loadScale : ℝ) (l : Fin 2) (h : ℕ)
    (x : EuclideanSpace ℝ (Fin 7)) : Fin 15 → ℝ :=
  newmarkVel (averageAccelerationScheme dt) (trussGlobalMass ρ) (fun _ ↦ 0)
    (trussGlobalStiffness E) (fun m _ ↦ loadScale • trussGlobalLoadVec l (m * dt)) 0 h x

/-- Definitional unfolding of `trussNewmarkVel`. -/
theorem trussNewmarkVel_def (E ρ dt loadScale : ℝ) (l : Fin 2) :
    trussNewmarkVel E ρ dt loadScale l = fun h x ↦
      newmarkVel (averageAccelerationScheme dt) (trussGlobalMass ρ) (fun _ ↦ 0)
        (trussGlobalStiffness E) (fun m _ ↦ loadScale • trussGlobalLoadVec l (m * dt)) 0 h x := by
  unfold trussNewmarkVel; rfl

/-- Undamped Newmark-$\beta$ (`averageAccelerationScheme dt`) acceleration trajectory
$\ddot{\mathbf{u}}_h^l$. -/
noncomputable def trussNewmarkAccel (E ρ dt loadScale : ℝ) (l : Fin 2) (h : ℕ)
    (x : EuclideanSpace ℝ (Fin 7)) : Fin 15 → ℝ :=
  newmarkAccel (averageAccelerationScheme dt) (trussGlobalMass ρ) (fun _ ↦ 0)
    (trussGlobalStiffness E) (fun m _ ↦ loadScale • trussGlobalLoadVec l (m * dt)) 0 h x

/-- Definitional unfolding of `trussNewmarkAccel`. -/
theorem trussNewmarkAccel_def (E ρ dt loadScale : ℝ) (l : Fin 2) :
    trussNewmarkAccel E ρ dt loadScale l = fun h x ↦
      newmarkAccel (averageAccelerationScheme dt) (trussGlobalMass ρ) (fun _ ↦ 0)
        (trussGlobalStiffness E) (fun m _ ↦ loadScale • trussGlobalLoadVec l (m * dt)) 0 h x := by
  unfold trussNewmarkAccel; rfl

/-- Nominal Table 5 (`loadScale = 1`) Newmark-$\beta$ displacement trajectory for the truss. -/
noncomputable def trussDefaultNewmarkDispl (dt : ℝ) (l : Fin 2) (h : ℕ)
    (x : EuclideanSpace ℝ (Fin 7)) : Fin 15 → ℝ :=
  trussNewmarkDispl trussYoungModulus trussDensity dt 1 l h x

/-- Definitional unfolding of `trussDefaultNewmarkDispl`. -/
theorem trussDefaultNewmarkDispl_def (dt : ℝ) (l : Fin 2) :
    trussDefaultNewmarkDispl dt l = trussNewmarkDispl trussYoungModulus trussDensity dt 1 l := by
  unfold trussDefaultNewmarkDispl; rfl

private lemma posSemidef_zero_matrix {ν : Type*} [Finite ν] : (0 : Matrix ν ν ℝ).PosSemidef := by
  cases nonempty_fintype ν
  exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.transpose_zero, fun v ↦ by simp⟩

/-- Undamped dynamic equilibrium at every step `h + 1` of the 13-bar truss Newmark-$\beta$
trajectory. -/
theorem isDynamicEquilibrium_trussNewmark_succ {E ρ dt : ℝ} (hE : 0 < E) (hρ : 0 < ρ)
    (hdt : 0 < dt) (loadScale : ℝ) (l : Fin 2) (h : ℕ) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : ∀ i : Fin 7, 0 < x i) :
    trussGlobalMass ρ x *ᵥ trussNewmarkAccel E ρ dt loadScale l (h + 1) x +
        trussGlobalStiffness E x *ᵥ trussNewmarkDispl E ρ dt loadScale l (h + 1) x =
      loadScale • trussGlobalLoadVec l (((h + 1 : ℕ) : ℝ) * dt) := by
  have heq := isDynamicEquilibrium_newmarkRollout_succ_of_isAdmissible
    (GeneralizedAlphaScheme.isNewmark_averageAccelerationScheme dt)
    (GeneralizedAlphaScheme.isAdmissible_averageAccelerationScheme hdt)
    (trussGlobalMass ρ) (fun _ ↦ 0) (trussGlobalStiffness E)
    (fun m _ ↦ loadScale • trussGlobalLoadVec l (m * dt)) 0 h
    (posDef_trussGlobalMass hρ hx) posSemidef_zero_matrix
    (posDef_trussGlobalStiffness hE hx).posSemidef
  rw [isDynamicEquilibrium_iff, Matrix.zero_mulVec, add_zero] at heq
  exact heq

private lemma truss_hunit {E ρ dt : ℝ} (hE : 0 < E) (hρ : 0 < ρ) (hdt : 0 < dt)
    {x : EuclideanSpace ℝ (Fin 7)} (hx : ∀ i : Fin 7, 0 < x i) :
    IsUnit ((averageAccelerationScheme dt).accelEffectiveMatrix (trussGlobalMass ρ x) 0
      (trussGlobalStiffness E x)) :=
  (averageAccelerationScheme dt).isUnit_accelEffectiveMatrix
    (GeneralizedAlphaScheme.isAdmissible_averageAccelerationScheme hdt)
    (posDef_trussGlobalMass hρ hx) posSemidef_zero_matrix
    (posDef_trussGlobalStiffness hE hx).posSemidef

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `trussNewmarkDispl ... l h` on `{x | ∀ i, 0 < x i}`. -/
theorem contDiffAt_trussNewmarkDispl {E ρ dt : ℝ} (hE : 0 < E) (hρ : 0 < ρ) (hdt : 0 < dt)
    (loadScale : ℝ) (l : Fin 2) (h : ℕ) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : ∀ i : Fin 7, 0 < x i) :
    ContDiffAt ℝ ⊤ (trussNewmarkDispl E ρ dt loadScale l h) x := by
  rw [trussNewmarkDispl_def]
  exact (contDiffAt_newmarkRollout (averageAccelerationScheme dt)
    (M := trussGlobalMass ρ) (C := fun _ ↦ 0) (K := trussGlobalStiffness E)
    (p := fun m _ ↦ loadScale • trussGlobalLoadVec l (m * dt)) (a₀ := 0)
    ((isMatrixContDiffAt_iff _ _ _).2 fun i j ↦ (contDiff_trussGlobalMass_apply ρ i j).contDiffAt)
    ((isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiffAt_const)
    ((isMatrixContDiffAt_iff _ _ _).2 fun i j ↦
      (contDiff_trussGlobalStiffness_apply E i j).contDiffAt)
    (fun _ ↦ contDiffAt_const) contDiffAt_const (truss_hunit hE hρ hdt hx) h).1

/-- Fréchet differentiability of `trussNewmarkDispl ... l h` on `{x | ∀ i, 0 < x i}`. -/
theorem differentiableAt_trussNewmarkDispl {E ρ dt : ℝ} (hE : 0 < E) (hρ : 0 < ρ) (hdt : 0 < dt)
    (loadScale : ℝ) (l : Fin 2) (h : ℕ) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : ∀ i : Fin 7, 0 < x i) :
    DifferentiableAt ℝ (trussNewmarkDispl E ρ dt loadScale l h) x :=
  ((contDiffAt_trussNewmarkDispl hE hρ hdt loadScale l h hx).of_le le_top).differentiableAt
    one_ne_zero

/-- Direct Sensitivity Analysis recurrence for `trussNewmarkDispl` on `{x | ∀ i, 0 < x i}`. -/
theorem fderiv_trussNewmarkDispl_eq_directSens {E ρ dt : ℝ} (hE : 0 < E) (hρ : 0 < ρ)
    (hdt : 0 < dt) (loadScale : ℝ) (l : Fin 2) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : ∀ i : Fin 7, 0 < x i) (dir : EuclideanSpace ℝ (Fin 7)) (h : ℕ) :
    fderiv ℝ (trussNewmarkDispl E ρ dt loadScale l h) x dir =
      newmarkDispl (averageAccelerationScheme dt)
        (fun _ ↦ trussGlobalMass ρ x) (fun _ ↦ 0) (fun _ ↦ trussGlobalStiffness E x)
        (fun m _ ↦ -(matrixFDeriv (trussGlobalMass ρ) x dir *ᵥ
            trussNewmarkAccel E ρ dt loadScale l m x) -
          matrixFDeriv (trussGlobalStiffness E) x dir *ᵥ
            trussNewmarkDispl E ρ dt loadScale l m x) 0 h x := by
  have hM_diff : IsMatrixDifferentiableAt (trussGlobalMass ρ) x :=
    (isMatrixDifferentiableAt_iff _ _).2 fun i j ↦
      ((contDiff_trussGlobalMass_apply ρ i j).of_le le_top).differentiable one_ne_zero
        |>.differentiableAt
  have hK_diff : IsMatrixDifferentiableAt (trussGlobalStiffness E) x :=
    (isMatrixDifferentiableAt_iff _ _).2 fun i j ↦
      ((contDiff_trussGlobalStiffness_apply E i j).of_le le_top).differentiable one_ne_zero
        |>.differentiableAt
  let S := averageAccelerationScheme dt
  let Mf := trussGlobalMass ρ
  let Kf := trussGlobalStiffness E
  let pf : ℕ → EuclideanSpace ℝ (Fin 7) → Fin 15 → ℝ :=
    fun m _ ↦ loadScale • trussGlobalLoadVec l (m * dt)
  have hds := fderiv_newmarkDispl_eq_directSens
    (GeneralizedAlphaScheme.isNewmark_averageAccelerationScheme dt) Mf (fun _ ↦ 0) Kf pf 0
    hM_diff ((isMatrixDifferentiableAt_iff _ _).2 fun _ _ ↦ differentiableAt_const _) hK_diff
    (fun _ ↦ differentiableAt_const _) (differentiableAt_const _) (truss_hunit hE hρ hdt hx) dir h
  have hp_eq : (fun m _ ↦ directSensPseudoLoad Mf (fun _ ↦ 0) Kf
      (newmarkDispl S Mf (fun _ ↦ 0) Kf pf 0 m) (newmarkVel S Mf (fun _ ↦ 0) Kf pf 0 m)
      (newmarkAccel S Mf (fun _ ↦ 0) Kf pf 0 m) (pf m) x dir) =
      fun m (_ : EuclideanSpace ℝ (Fin 7)) ↦
        -(matrixFDeriv Mf x dir *ᵥ trussNewmarkAccel E ρ dt loadScale l m x) -
          matrixFDeriv Kf x dir *ᵥ trussNewmarkDispl E ρ dt loadScale l m x := by
    funext m _
    simp [directSensPseudoLoad_apply, S, Mf, Kf, pf, trussNewmarkDispl_def, trussNewmarkAccel_def]
  have ha_eq : (fun _ : EuclideanSpace ℝ (Fin 7) ↦
      fderiv ℝ (0 : EuclideanSpace ℝ (Fin 7) → Fin 15 → ℝ) x dir) = 0 := by ext _ _; simp
  rw [trussNewmarkDispl_def]; rw [hp_eq, ha_eq] at hds; exact hds

/-- Dynamic optimization problem $(\mathcal{P}^3_D)$. -/
noncomputable def trussDynProgram (E ρ σMax dt loadScale : ℝ) (xMin xMax : Fin 7 → ℝ)
    (s_t n_t : ℕ) : NonlinearProgram (EuclideanSpace ℝ (Fin 7)) Empty
      (((Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕ (Fin 2 × Fin 13 × TrussWindow s_t n_t)) ⊕
        (Fin 7 ⊕ Fin 7)) :=
  dynResponseProgram xMin xMax (fun x _ ↦ trussVolumeObj x)
    (fun m x u ↦ match m with
      | Sum.inl (l, b, k) => trussStressCon σMax (trussBarStress E b (u (l, k)))
      | Sum.inr (l, b, k) =>
          trussBucklingCon (trussBarStress E b (u (l, k))) (trussBarBucklingStress E b x))
    (fun lk x ↦ trussNewmarkDispl E ρ dt loadScale lk.1 lk.2.1.1 x)

/-- Definitional unfolding of `trussDynProgram`. -/
theorem trussDynProgram_def (E ρ σMax dt loadScale : ℝ) (xMin xMax : Fin 7 → ℝ) (s_t n_t : ℕ) :
    trussDynProgram E ρ σMax dt loadScale xMin xMax s_t n_t =
      dynResponseProgram xMin xMax (fun x _ ↦ trussVolumeObj x)
        (fun m x u ↦ match m with
          | Sum.inl (l, b, k) => trussStressCon σMax (trussBarStress E b (u (l, k)))
          | Sum.inr (l, b, k) =>
              trussBucklingCon (trussBarStress E b (u (l, k))) (trussBarBucklingStress E b x))
        (fun lk x ↦ trussNewmarkDispl E ρ dt loadScale lk.1 lk.2.1.1 x) := by
  unfold trussDynProgram; rfl

/-- F-ESL sub-problem $(\mathcal{P}^3_{S,W})$ at `xW`. -/
noncomputable def trussFeslProgram (E ρ σMax dt loadScale : ℝ) (xMin xMax : Fin 7 → ℝ)
    (s_t n_t : ℕ) (xW : EuclideanSpace ℝ (Fin 7)) : NonlinearProgram (EuclideanSpace ℝ (Fin 7))
      Empty (((Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕ (Fin 2 × Fin 13 × TrussWindow s_t n_t)) ⊕
        (Fin 7 ⊕ Fin 7)) :=
  feslSubproblemProgram xMin xMax (fun x _ ↦ trussVolumeObj x)
    (fun m x u ↦ match m with
      | Sum.inl (l, b, k) => trussStressCon σMax (trussBarStress E b (u (l, k)))
      | Sum.inr (l, b, k) =>
          trussBucklingCon (trussBarStress E b (u (l, k))) (trussBarBucklingStress E b x))
    (trussGlobalStiffness E)
    (fun lk x ↦ trussNewmarkDispl E ρ dt loadScale lk.1 lk.2.1.1 x) xW

/-- Definitional unfolding of `trussFeslProgram`. -/
theorem trussFeslProgram_def (E ρ σMax dt loadScale : ℝ) (xMin xMax : Fin 7 → ℝ) (s_t n_t : ℕ)
    (xW : EuclideanSpace ℝ (Fin 7)) :
    trussFeslProgram E ρ σMax dt loadScale xMin xMax s_t n_t xW =
      feslSubproblemProgram xMin xMax (fun x _ ↦ trussVolumeObj x)
        (fun m x u ↦ match m with
          | Sum.inl (l, b, k) => trussStressCon σMax (trussBarStress E b (u (l, k)))
          | Sum.inr (l, b, k) =>
              trussBucklingCon (trussBarStress E b (u (l, k))) (trussBarBucklingStress E b x))
        (trussGlobalStiffness E)
        (fun lk x ↦ trussNewmarkDispl E ρ dt loadScale lk.1 lk.2.1.1 x) xW := by
  unfold trussFeslProgram; rfl

/-- Section 5.3 specialization of `trussDynProgram` with `loadScale = 1` and steel constants. -/
noncomputable def trussDefaultDynProgram (dt : ℝ) (s_t n_t : ℕ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 7)) Empty
      (((Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕ (Fin 2 × Fin 13 × TrussWindow s_t n_t)) ⊕
        (Fin 7 ⊕ Fin 7)) :=
  trussDynProgram trussYoungModulus trussDensity trussSigmaMax dt 1
    (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t

/-- Definitional unfolding of `trussDefaultDynProgram`. -/
theorem trussDefaultDynProgram_def (dt : ℝ) (s_t n_t : ℕ) :
    trussDefaultDynProgram dt s_t n_t = trussDynProgram trussYoungModulus trussDensity trussSigmaMax
      dt 1 (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t := by
  unfold trussDefaultDynProgram; rfl

/-- Section 5.3 specialization of `trussFeslProgram` with `loadScale = 1` and steel constants. -/
noncomputable def trussDefaultFeslProgram (dt : ℝ) (s_t n_t : ℕ) (xW : EuclideanSpace ℝ (Fin 7)) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 7)) Empty
      (((Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕ (Fin 2 × Fin 13 × TrussWindow s_t n_t)) ⊕
        (Fin 7 ⊕ Fin 7)) :=
  trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt 1
    (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xW

/-- Definitional unfolding of `trussDefaultFeslProgram`. -/
theorem trussDefaultFeslProgram_def (dt : ℝ) (s_t n_t : ℕ) (xW : EuclideanSpace ℝ (Fin 7)) :
    trussDefaultFeslProgram dt s_t n_t xW = trussFeslProgram trussYoungModulus trussDensity
      trussSigmaMax dt 1 (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xW := by
  unfold trussDefaultFeslProgram; rfl

/-- Exact Section 5.3 constraint count (`52052`) on the evaluation window `s_t = 1500, n_t = 2500`
($t \in [30, 50]\text{ s}$ at $\Delta t = 0.02\text{ s}$, `1001` steps). -/
theorem trussDefault_constraint_card_eq : Fintype.card ((Fin 2 × Fin 13 × TrussWindow 1500 2500) ⊕
    (Fin 2 × Fin 13 × TrussWindow 1500 2500)) = 52052 := by simp [card_trussWindow]

/-- **Buckling-denominator positivity guard**: every box-feasible design (`∀ i, trussXMin ≤ x i`)
has strictly positive Euler buckling stress `0 < trussBarBucklingStress trussYoungModulus b x`. -/
theorem trussBarBucklingStress_pos_of_boxFeasible {x : EuclideanSpace ℝ (Fin 7)}
    (hx : ∀ i : Fin 7, trussXMin ≤ x i) (b : Fin 13) :
    0 < trussBarBucklingStress trussYoungModulus b x :=
  trussBarBucklingStress_pos trussYoungModulus_pos b (trussXMin_pos.trans_le (hx _))

/-- **Non-collapse guard from yield-stress feasibility**: when `0 < σMax < E`, any global
displacement `u` satisfying `trussStressCon σMax (trussBarStress E b u) ≤ 0` has non-collapsed
deformed bar length `trussBarDeformedLength b u ≠ 0` (since bar collapse `L = 0` yields axial stress
`|E * (-L₀ / L₀)| = E > σMax`). -/
theorem trussBarDeformedLength_ne_zero_of_stressCon_nonpos {E σMax : ℝ} (hE : 0 < E)
    (hσMax : 0 < σMax) (hσMax_lt : σMax < E) (b : Fin 13) (u : Fin 15 → ℝ)
    (hcon : trussStressCon σMax (trussBarStress E b u) ≤ 0) :
    trussBarDeformedLength b u ≠ 0 := by
  intro hL
  have habs : |trussBarStress E b u| ≤ σMax := abs_le.2 ((trussStressCon_nonpos_iff hσMax).1 hcon)
  have hL₀ : trussInitialLength b ≠ 0 := trussInitialLength_ne_zero b
  have hstress : |trussBarStress E b u| = E := by
    rw [trussBarStress_def, barAxialStress_def, barAxialStrain_def,
      ← trussBarDeformedLength_def, ← trussInitialLength_def, hL, zero_sub, neg_div,
      div_self hL₀, mul_neg_one, abs_neg, abs_of_pos hE]
  linarith

private lemma trussBarDeformedLength_eq (b : Fin 13) (u : Fin 15 → ℝ) :
    trussBarDeformedLength b u =
      ‖(trussNodeCoord (trussBarNodes b).1 + trussNodalDispl u (trussBarNodes b).1) -
        (trussNodeCoord (trussBarNodes b).2 + trussNodalDispl u (trussBarNodes b).2)‖ := by
  rw [trussBarDeformedLength_def, deformedBarLength_def, deformedNodePos_def, deformedNodePos_def]

private lemma truss_hK_cd (E : ℝ) (xStar : EuclideanSpace ℝ (Fin 7)) :
    IsMatrixContDiffAt 1 (trussGlobalStiffness E) xStar :=
  (isMatrixContDiffAt_iff _ _ _).2 fun i j ↦
    (contDiff_trussGlobalStiffness_apply E i j).contDiffAt.of_le le_top

private lemma truss_hK_diff (E : ℝ) (xStar : EuclideanSpace ℝ (Fin 7)) :
    IsMatrixDifferentiableAt (trussGlobalStiffness E) xStar :=
  (truss_hK_cd E xStar).isMatrixDifferentiableAt one_ne_zero

private lemma truss_hfc {s_t n_t : ℕ}
    (z : EuclideanSpace ℝ (Fin 7) × ((Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ)) :
    DifferentiableAt ℝ (Function.uncurry
      (fun (x : EuclideanSpace ℝ (Fin 7)) (_ : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ) ↦
        trussVolumeObj x)) z :=
  ((contDiff_trussVolumeObj.comp contDiff_fst).of_le
    le_top).differentiable one_ne_zero |>.differentiableAt

private lemma truss_stress_uncurry_eq (E σMax : ℝ) {s_t n_t : ℕ} (l : Fin 2) (b : Fin 13)
    (k : TrussWindow s_t n_t) :
    Function.uncurry (fun (_ : EuclideanSpace ℝ (Fin 7))
        (u : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ) ↦
        trussStressCon σMax (trussBarStress E b (u (l, k)))) =
      fun p ↦ |trussBarStress E b (p.2 (l, k))| / σMax - 1 := by
  ext p; exact trussStressCon_def σMax _

private lemma contDiffAt_trussStressArg {E : ℝ} {s_t n_t : ℕ}
    (xStar : EuclideanSpace ℝ (Fin 7)) (uStar : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ)
    (l : Fin 2) (b : Fin 13) (k : TrussWindow s_t n_t)
    (hnoncoll : trussBarDeformedLength b (uStar (l, k)) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 7) ×
      ((Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ) ↦ trussBarStress E b (p.2 (l, k)))
      (xStar, uStar) := by
  let evalLK : EuclideanSpace ℝ (Fin 7) × ((Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ) →L[ℝ]
      Fin 15 → ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (l, k)).comp (ContinuousLinearMap.snd ℝ _ _)
  exact (contDiffAt_trussBarStress hnoncoll).comp (g := trussBarStress E b) (f := ⇑evalLK)
    (xStar, uStar) evalLK.contDiff.contDiffAt

private lemma contDiffAt_trussBucklingUncurry {E : ℝ} (hE : 0 < E) {s_t n_t : ℕ}
    {xStar : EuclideanSpace ℝ (Fin 7)} (hxStar : ∀ i : Fin 7, 0 < xStar i)
    (uStar : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ)
    (l : Fin 2) (b : Fin 13) (k : TrussWindow s_t n_t)
    (hnoncoll : trussBarDeformedLength b (uStar (l, k)) ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry fun x u ↦
        trussBucklingCon (trussBarStress E b (u (l, k))) (trussBarBucklingStress E b x))
      (xStar, uStar) := by
  have heq : Function.uncurry (fun (x : EuclideanSpace ℝ (Fin 7))
      (u : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ) ↦
      trussBucklingCon (trussBarStress E b (u (l, k))) (trussBarBucklingStress E b x)) =
      fun p ↦ -1 - trussBarStress E b (p.2 (l, k)) / trussBarBucklingStress E b p.1 := by
    ext p; exact trussBucklingCon_def _ _
  rw [heq]
  have hbuck : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin 7) ×
      ((Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ) ↦ trussBarBucklingStress E b p.1)
      (xStar, uStar) :=
    ((contDiff_trussBarBucklingStress E b).comp contDiff_fst).contDiffAt.of_le le_top
  exact contDiffAt_const.sub (((contDiffAt_trussStressArg xStar uStar l b k
    hnoncoll).of_le le_top).div hbuck (trussBarBucklingStress_pos hE b (hxStar _)).ne')

private lemma truss_hgCont {E : ℝ} (hE : 0 < E) (σMax : ℝ) {s_t n_t : ℕ}
    {xStar : EuclideanSpace ℝ (Fin 7)} (hxStar : ∀ i : Fin 7, 0 < xStar i)
    (uStar : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ)
    (hnoncoll : ∀ l (k : TrussWindow s_t n_t) b, trussBarDeformedLength b (uStar (l, k)) ≠ 0)
    (m : (Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕ (Fin 2 × Fin 13 × TrussWindow s_t n_t)) :
    ContinuousAt (Function.uncurry fun x u ↦ match m with
      | Sum.inl (l, b, k) => trussStressCon σMax (trussBarStress E b (u (l, k)))
      | Sum.inr (l, b, k) =>
          trussBucklingCon (trussBarStress E b (u (l, k))) (trussBarBucklingStress E b x))
      (xStar, uStar) := by
  rcases m with ⟨l, b, k⟩ | ⟨l, b, k⟩
  · rw [truss_stress_uncurry_eq]
    exact continuousAt_abs_div_sub_one σMax
      (contDiffAt_trussStressArg xStar uStar l b k (hnoncoll l k b)).continuousAt
  · exact (contDiffAt_trussBucklingUncurry hE hxStar uStar l b k (hnoncoll l k b)).continuousAt

private lemma truss_hgSmooth {E σMax : ℝ} (hE : 0 < E) (hσMax : 0 < σMax) {s_t n_t : ℕ}
    {xStar : EuclideanSpace ℝ (Fin 7)} (hxStar : ∀ i : Fin 7, 0 < xStar i)
    (uStar : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ)
    (hnoncoll : ∀ l (k : TrussWindow s_t n_t) b, trussBarDeformedLength b (uStar (l, k)) ≠ 0)
    (m : (Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕ (Fin 2 × Fin 13 × TrussWindow s_t n_t))
    (hm : (match m with
      | Sum.inl (l, b, k) => trussStressCon σMax (trussBarStress E b (uStar (l, k)))
      | Sum.inr (l, b, k) =>
          trussBucklingCon (trussBarStress E b (uStar (l, k))) (trussBarBucklingStress E b xStar)) =
        0) :
    ContDiffAt ℝ 1 (Function.uncurry fun x u ↦ match m with
      | Sum.inl (l, b, k) => trussStressCon σMax (trussBarStress E b (u (l, k)))
      | Sum.inr (l, b, k) =>
          trussBucklingCon (trussBarStress E b (u (l, k))) (trussBarBucklingStress E b x))
      (xStar, uStar) := by
  rcases m with ⟨l, b, k⟩ | ⟨l, b, k⟩
  · rw [truss_stress_uncurry_eq]
    exact contDiffAt_abs_div_sub_one hσMax (by simpa [trussStressCon_def] using hm)
      ((contDiffAt_trussStressArg xStar uStar l b k (hnoncoll l k b)).of_le le_top)
  · exact contDiffAt_trussBucklingUncurry hE hxStar uStar l b k (hnoncoll l k b)

private lemma truss_fesl_equiv {E ρ σMax dt : ℝ} (hE : 0 < E) (hρ : 0 < ρ)
    (hσMax : 0 < σMax) (hdt : 0 < dt) (loadScale : ℝ) (xMin xMax : Fin 7 → ℝ) (s_t n_t : ℕ)
    {xStar : EuclideanSpace ℝ (Fin 7)} (hxStar : ∀ i : Fin 7, 0 < xStar i)
    (hnoncoll : ∀ l (k : TrussWindow s_t n_t) b,
      trussBarDeformedLength b (trussNewmarkDispl E ρ dt loadScale l k.1.1 xStar) ≠ 0)
    (μ : Empty → ℝ)
    (lam : (((Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕
      (Fin 2 × Fin 13 × TrussWindow s_t n_t)) ⊕ (Fin 7 ⊕ Fin 7)) → ℝ) :
    ((trussFeslProgram E ρ σMax dt loadScale xMin xMax s_t n_t xStar).IsKKTPoint
        xStar μ lam ↔
      (trussDynProgram E ρ σMax dt loadScale xMin xMax s_t n_t).IsKKTPoint
        xStar μ lam) ∧
    ((trussFeslProgram E ρ σMax dt loadScale xMin xMax s_t n_t xStar).HasLICQ xStar ↔
      (trussDynProgram E ρ σMax dt loadScale xMin xMax s_t n_t).HasLICQ xStar) := by
  rw [trussFeslProgram_def, trussDynProgram_def]
  let fc := fun (x : EuclideanSpace ℝ (Fin 7)) (_ : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ) ↦
    trussVolumeObj x
  let g := fun (m : (Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕
      (Fin 2 × Fin 13 × TrussWindow s_t n_t)) (x : EuclideanSpace ℝ (Fin 7))
      (u : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ) ↦ match m with
    | Sum.inl (l, b, k) => trussStressCon σMax (trussBarStress E b (u (l, k)))
    | Sum.inr (l, b, k) =>
        trussBucklingCon (trussBarStress E b (u (l, k))) (trussBarBucklingStress E b x)
  let K := trussGlobalStiffness E
  let u := fun (lk : Fin 2 × TrussWindow s_t n_t) x ↦
    trussNewmarkDispl E ρ dt loadScale lk.1 lk.2.1.1 x
  have hunit : IsUnit (K xStar) := (posDef_trussGlobalStiffness hE hxStar).isUnit
  have hK : IsMatrixDifferentiableAt K xStar := truss_hK_diff E xStar
  have hu : ∀ lk, DifferentiableAt ℝ (u lk) xStar := fun lk ↦
    differentiableAt_trussNewmarkDispl hE hρ hdt loadScale lk.1 lk.2.1.1 hxStar
  have hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun lk ↦ u lk xStar) :=
    truss_hfc _
  have hg : ∀ m, g m xStar (fun lk ↦ u lk xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun lk ↦ u lk xStar) := fun m hm ↦
    (truss_hgSmooth hE hσMax hxStar (fun lk ↦ u lk xStar) hnoncoll m hm).differentiableAt
      one_ne_zero
  exact ⟨feslSubproblemProgram_isKKTPoint_iff xMin xMax fc g (K := K) (u := u) (xStar := xStar)
      μ lam hunit hK hu hfc hg,
    feslSubproblemProgram_hasLICQ_iff xMin xMax fc g (K := K) (u := u) (xStar := xStar)
      hunit hK hu hg⟩

/-- **Section 5.3 KKT equivalence**: at any positive design `xStar` with non-collapsed bars on
the evaluation window, `(μ, lam)` is a KKT pair for `trussFeslProgram ... xStar` iff it is a KKT
pair for `trussDynProgram`, with no assumption that inactive axial stresses are nonzero. -/
theorem trussFeslProgram_isKKTPoint_iff {E ρ σMax dt : ℝ} (hE : 0 < E) (hρ : 0 < ρ)
    (hσMax : 0 < σMax) (hdt : 0 < dt) (loadScale : ℝ) (xMin xMax : Fin 7 → ℝ) (s_t n_t : ℕ)
    {xStar : EuclideanSpace ℝ (Fin 7)} (hxStar : ∀ i : Fin 7, 0 < xStar i)
    (hnoncoll : ∀ l (k : TrussWindow s_t n_t) b,
      trussBarDeformedLength b (trussNewmarkDispl E ρ dt loadScale l k.1.1 xStar) ≠ 0)
    (μ : Empty → ℝ)
    (lam : (((Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕
      (Fin 2 × Fin 13 × TrussWindow s_t n_t)) ⊕ (Fin 7 ⊕ Fin 7)) → ℝ) :
    (trussFeslProgram E ρ σMax dt loadScale xMin xMax s_t n_t xStar).IsKKTPoint xStar μ lam ↔
      (trussDynProgram E ρ σMax dt loadScale xMin xMax s_t n_t).IsKKTPoint xStar μ lam :=
  (truss_fesl_equiv hE hρ hσMax hdt loadScale xMin xMax s_t n_t hxStar hnoncoll μ lam).1

/-- **Section 5.3 LICQ equivalence**: at any positive design `xStar` with non-collapsed bars on
the evaluation window, `trussFeslProgram ... xStar` satisfies LICQ at `xStar` iff `trussDynProgram`
satisfies LICQ at `xStar`. -/
theorem trussFeslProgram_hasLICQ_iff {E ρ σMax dt : ℝ} (hE : 0 < E) (hρ : 0 < ρ)
    (hσMax : 0 < σMax) (hdt : 0 < dt) (loadScale : ℝ) (xMin xMax : Fin 7 → ℝ) (s_t n_t : ℕ)
    {xStar : EuclideanSpace ℝ (Fin 7)} (hxStar : ∀ i : Fin 7, 0 < xStar i)
    (hnoncoll : ∀ l (k : TrussWindow s_t n_t) b,
      trussBarDeformedLength b (trussNewmarkDispl E ρ dt loadScale l k.1.1 xStar) ≠ 0) :
    (trussFeslProgram E ρ σMax dt loadScale xMin xMax s_t n_t xStar).HasLICQ xStar ↔
      (trussDynProgram E ρ σMax dt loadScale xMin xMax s_t n_t).HasLICQ xStar :=
  (truss_fesl_equiv hE hρ hσMax hdt loadScale xMin xMax s_t n_t hxStar hnoncoll
    isEmptyElim 0).2

/-- **Section 5.3 F-ESL fixed-point optimality theorem**: if `xStar` is a feasible local minimizer
of `trussFeslProgram ... xStar` satisfying LICQ with `∀ i, 0 < xMin i` and `σMax < E`, then
non-collapse holds automatically across the evaluation window and there exists a unique multiplier
pair `(μ, lam)` certifying KKT optimality for both `trussFeslProgram` and `trussDynProgram`. -/
theorem existsUnique_trussDynKKT_of_isLocalMinOn_fesl {E ρ σMax dt : ℝ} (hE : 0 < E) (hρ : 0 < ρ)
    (hσMax : 0 < σMax) (hσMax_lt : σMax < E) (hdt : 0 < dt) (loadScale : ℝ)
    {xMin xMax : Fin 7 → ℝ} (hxMin : ∀ i : Fin 7, 0 < xMin i) (s_t n_t : ℕ)
    {xStar : EuclideanSpace ℝ (Fin 7)}
    (hfeas : (trussFeslProgram E ρ σMax dt loadScale xMin xMax s_t n_t xStar).IsFeasible xStar)
    (hmin : IsLocalMinOn
      (trussFeslProgram E ρ σMax dt loadScale xMin xMax s_t n_t xStar).obj
      (trussFeslProgram E ρ σMax dt loadScale xMin xMax s_t n_t xStar).feasibleSet xStar)
    (hlicq : (trussFeslProgram E ρ σMax dt loadScale xMin xMax s_t n_t xStar).HasLICQ xStar) :
    ∃! p : (Empty → ℝ) × ((((Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕
        (Fin 2 × Fin 13 × TrussWindow s_t n_t)) ⊕ (Fin 7 ⊕ Fin 7)) → ℝ),
      (trussFeslProgram E ρ σMax dt loadScale xMin xMax s_t n_t xStar).IsKKTPoint
          xStar p.1 p.2 ∧
        (trussDynProgram E ρ σMax dt loadScale xMin xMax s_t n_t).IsKKTPoint
          xStar p.1 p.2 := by
  rw [trussFeslProgram_def] at hfeas hmin hlicq ⊢; rw [trussDynProgram_def]
  have hlow : ∀ i : Fin 7, 0 ≤ xStar i - xMin i := fun i ↦ by
    simpa [feslSubproblemProgram_ineqCon_lower] using hfeas.2 (Sum.inr (Sum.inl i))
  have hxStar : ∀ i : Fin 7, 0 < xStar i := fun i ↦ (hxMin i).trans_le (sub_nonneg.mp (hlow i))
  let fc := fun (x : EuclideanSpace ℝ (Fin 7)) (_ : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ) ↦
    trussVolumeObj x
  let g := fun (m : (Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕
      (Fin 2 × Fin 13 × TrussWindow s_t n_t)) (x : EuclideanSpace ℝ (Fin 7))
      (u : (Fin 2 × TrussWindow s_t n_t) → Fin 15 → ℝ) ↦ match m with
    | Sum.inl (l, b, k) => trussStressCon σMax (trussBarStress E b (u (l, k)))
    | Sum.inr (l, b, k) =>
        trussBucklingCon (trussBarStress E b (u (l, k))) (trussBarBucklingStress E b x)
  let K := trussGlobalStiffness E
  let u := fun (lk : Fin 2 × TrussWindow s_t n_t) x ↦
    trussNewmarkDispl E ρ dt loadScale lk.1 lk.2.1.1 x
  have hunit : IsUnit (K xStar) := (posDef_trussGlobalStiffness hE hxStar).isUnit
  have hfeas_dyn := (feslSubproblemProgram_isFeasible_iff xMin xMax fc g u hunit).1 hfeas
  rw [dynResponseProgram_def, responseProgram_isFeasible_iff] at hfeas_dyn
  have hnoncoll : ∀ l (k : TrussWindow s_t n_t) b,
      trussBarDeformedLength b (trussNewmarkDispl E ρ dt loadScale l k.1.1 xStar) ≠ 0 :=
    fun l k b ↦ trussBarDeformedLength_ne_zero_of_stressCon_nonpos hE hσMax hσMax_lt b _
      (hfeas_dyn.1 (Sum.inl (l, b, k)))
  have hK_cd : IsMatrixContDiffAt 1 K xStar := truss_hK_cd E xStar
  have hu : ∀ lk, DifferentiableAt ℝ (u lk) xStar := fun lk ↦
    differentiableAt_trussNewmarkDispl hE hρ hdt loadScale lk.1 lk.2.1.1 hxStar
  have hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun lk ↦ u lk xStar) :=
    truss_hfc _
  have hgCont : ∀ m, ContinuousAt (Function.uncurry (g m)) (xStar, fun lk ↦ u lk xStar) :=
    fun m ↦ truss_hgCont hE σMax hxStar (fun lk ↦ u lk xStar) hnoncoll m
  have hgSmooth : ∀ m, g m xStar (fun lk ↦ u lk xStar) = 0 →
      ContDiffAt ℝ 1 (Function.uncurry (g m)) (xStar, fun lk ↦ u lk xStar) := fun m hm ↦
    truss_hgSmooth hE hσMax hxStar (fun lk ↦ u lk xStar) hnoncoll m hm
  exact existsUnique_dynKKT_of_isLocalMinOn_feslSubproblem_of_feslHasLICQ
    xMin xMax fc g (K := K) (u := u) (xStar := xStar)
    hfeas hmin hunit hK_cd hu hfc hgCont hgSmooth hlicq

/-- Section 5.3 (`loadScale = 1`) KKT equivalence. -/
theorem trussDefaultFeslProgram_isKKTPoint_iff {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ)
    {xStar : EuclideanSpace ℝ (Fin 7)} (hxStar : ∀ i : Fin 7, 0 < xStar i)
    (hnoncoll : ∀ l (k : TrussWindow s_t n_t) b,
      trussBarDeformedLength b (trussDefaultNewmarkDispl dt l k.1.1 xStar) ≠ 0) (μ : Empty → ℝ)
    (lam : (((Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕ (Fin 2 × Fin 13 × TrussWindow s_t n_t)) ⊕
      (Fin 7 ⊕ Fin 7)) → ℝ) :
    (trussDefaultFeslProgram dt s_t n_t xStar).IsKKTPoint xStar μ lam ↔
      (trussDefaultDynProgram dt s_t n_t).IsKKTPoint xStar μ lam :=
  trussFeslProgram_isKKTPoint_iff trussYoungModulus_pos trussDensity_pos trussSigmaMax_pos hdt 1
    _ _ s_t n_t hxStar hnoncoll μ lam

/-- Section 5.3 (`loadScale = 1`) LICQ equivalence. -/
theorem trussDefaultFeslProgram_hasLICQ_iff {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ)
    {xStar : EuclideanSpace ℝ (Fin 7)} (hxStar : ∀ i : Fin 7, 0 < xStar i)
    (hnoncoll : ∀ l (k : TrussWindow s_t n_t) b,
      trussBarDeformedLength b (trussDefaultNewmarkDispl dt l k.1.1 xStar) ≠ 0) :
    (trussDefaultFeslProgram dt s_t n_t xStar).HasLICQ xStar ↔
      (trussDefaultDynProgram dt s_t n_t).HasLICQ xStar :=
  trussFeslProgram_hasLICQ_iff trussYoungModulus_pos trussDensity_pos trussSigmaMax_pos hdt 1
    _ _ s_t n_t hxStar hnoncoll

/-- Section 5.3 (`loadScale = 1`) specialization of `existsUnique_trussDynKKT_of_isLocalMinOn_fesl`.
-/
theorem existsUnique_trussDefaultDynKKT_of_isLocalMinOn_fesl {dt : ℝ} (hdt : 0 < dt)
    (s_t n_t : ℕ) {xStar : EuclideanSpace ℝ (Fin 7)}
    (hfeas : (trussDefaultFeslProgram dt s_t n_t xStar).IsFeasible xStar)
    (hmin : IsLocalMinOn (trussDefaultFeslProgram dt s_t n_t xStar).obj
      (trussDefaultFeslProgram dt s_t n_t xStar).feasibleSet xStar)
    (hlicq : (trussDefaultFeslProgram dt s_t n_t xStar).HasLICQ xStar) :
    ∃! p : (Empty → ℝ) × ((((Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕
        (Fin 2 × Fin 13 × TrussWindow s_t n_t)) ⊕ (Fin 7 ⊕ Fin 7)) → ℝ),
      (trussDefaultFeslProgram dt s_t n_t xStar).IsKKTPoint xStar p.1 p.2 ∧
        (trussDefaultDynProgram dt s_t n_t).IsKKTPoint xStar p.1 p.2 :=
  existsUnique_trussDynKKT_of_isLocalMinOn_fesl trussYoungModulus_pos trussDensity_pos
    trussSigmaMax_pos trussSigmaMax_lt_trussYoungModulus hdt 1 (fun _ ↦ trussXMin_pos)
    s_t n_t hfeas hmin hlicq

private lemma exists_pos_loadScale_strict_trussCon {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ i : Fin 7, 0 < x₀ i) :
    ∃ loadScale : ℝ, 0 < loadScale ∧
      (∀ m : (Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕ (Fin 2 × Fin 13 × TrussWindow s_t n_t),
        (match m with
          | Sum.inl (l, b, k) => trussStressCon trussSigmaMax (trussBarStress trussYoungModulus b
              (trussNewmarkDispl trussYoungModulus trussDensity dt loadScale l k.1.1 x₀))
          | Sum.inr (l, b, k) => trussBucklingCon (trussBarStress trussYoungModulus b
              (trussNewmarkDispl trussYoungModulus trussDensity dt loadScale l k.1.1 x₀))
              (trussBarBucklingStress trussYoungModulus b x₀)) < 0) ∧
      (∀ (l : Fin 2) (k : TrussWindow s_t n_t) (b : Fin 13),
        trussBarDeformedLength b (trussNewmarkDispl trussYoungModulus trussDensity dt loadScale
          l k.1.1 x₀) ≠ 0) := by
  let S := averageAccelerationScheme dt
  let M₀ := trussGlobalMass trussDensity x₀
  let K₀ := trussGlobalStiffness trussYoungModulus x₀
  let pScale : Fin 2 → ℕ → ℝ → (Fin 15 → ℝ) :=
    fun l m s ↦ s • trussGlobalLoadVec l (m * dt)
  have hzc : ∀ l h, newmarkDispl S (fun _ ↦ M₀) (fun _ ↦ 0) (fun _ ↦ K₀) (pScale l) 0 h 0 = 0 ∧
      ContinuousAt (newmarkDispl S (fun _ ↦ M₀) (fun _ ↦ 0) (fun _ ↦ K₀) (pScale l) 0 h) 0 :=
    fun l h ↦ newmarkDispl_zero_and_continuousAt hdt (posDef_trussGlobalMass trussDensity_pos hx₀)
      posSemidef_zero_matrix (posDef_trussGlobalStiffness trussYoungModulus_pos hx₀).posSemidef
      (pScale l) (fun m ↦ by simp [pScale])
      (fun m ↦ (contDiff_id.smul contDiff_const).contDiffAt) h
  have heq_displ : ∀ s l h, trussNewmarkDispl trussYoungModulus trussDensity dt s l h x₀ =
      newmarkDispl S (fun _ ↦ M₀) (fun _ ↦ 0) (fun _ ↦ K₀) (pScale l) 0 h s := fun s l h ↦ by
    rw [trussNewmarkDispl_def]
    exact newmarkDispl_eq_of_pointwise _ _ _ _ _ _ x₀ _ _ _ _ _ s rfl rfl rfl (fun _ ↦ rfl) rfl h
  have hzero_u : ∀ l h, trussNewmarkDispl trussYoungModulus trussDensity dt 0 l h x₀ = 0 :=
    fun l h ↦ by rw [heq_displ, (hzc l h).1]
  have hcont_u : ∀ l h, ContinuousAt
      (fun s ↦ trussNewmarkDispl trussYoungModulus trussDensity dt s l h x₀) 0 := fun l h ↦ by
    simp_rw [heq_displ]; exact (hzc l h).2
  have hcont_σ : ∀ l h b, ContinuousAt (fun s ↦ trussBarStress trussYoungModulus b
      (trussNewmarkDispl trussYoungModulus trussDensity dt s l h x₀)) 0 := fun l h b ↦
    ((contDiffAt_trussBarStress_zero trussYoungModulus b).continuousAt).comp_of_eq
      (hcont_u l h) (hzero_u l h)
  have hevt_con : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ m :
      (Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕ (Fin 2 × Fin 13 × TrussWindow s_t n_t),
      (match m with
        | Sum.inl (l, b, k) => trussStressCon trussSigmaMax (trussBarStress trussYoungModulus b
            (trussNewmarkDispl trussYoungModulus trussDensity dt s l k.1.1 x₀))
        | Sum.inr (l, b, k) => trussBucklingCon (trussBarStress trussYoungModulus b
            (trussNewmarkDispl trussYoungModulus trussDensity dt s l k.1.1 x₀))
            (trussBarBucklingStress trussYoungModulus b x₀)) < 0 := by
    rw [Filter.eventually_all]; rintro (⟨l, b, k⟩ | ⟨l, b, k⟩)
    · have hc : ContinuousAt (fun s ↦ trussStressCon trussSigmaMax (trussBarStress
          trussYoungModulus b (trussNewmarkDispl trussYoungModulus trussDensity dt s l k.1.1
            x₀))) 0 := by
        simp_rw [trussStressCon_def]; exact continuousAt_abs_div_sub_one _ (hcont_σ l k.1.1 b)
      exact hc.eventually (Iio_mem_nhds (by
        dsimp only; rw [hzero_u, trussBarStress_zero, trussStressCon_def]; norm_num))
    · have hc : ContinuousAt (fun s ↦ trussBucklingCon (trussBarStress trussYoungModulus b
          (trussNewmarkDispl trussYoungModulus trussDensity dt s l k.1.1 x₀))
          (trussBarBucklingStress trussYoungModulus b x₀)) 0 := by
        simp_rw [trussBucklingCon_def]
        exact continuousAt_const.sub ((hcont_σ l k.1.1 b).div_const _)
      exact hc.eventually (Iio_mem_nhds (by
        dsimp only; rw [hzero_u, trussBarStress_zero, trussBucklingCon_def]; norm_num))
  have hevt_len : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ (l : Fin 2) (k : TrussWindow s_t n_t) (b : Fin 13),
      0 < trussBarDeformedLength b (trussNewmarkDispl trussYoungModulus trussDensity dt s l k.1.1
        x₀) := by
    rw [Filter.eventually_all]; intro l; rw [Filter.eventually_all]; intro k
    rw [Filter.eventually_all]; intro b
    have hc : Continuous (fun u ↦ trussBarDeformedLength b u) := by
      simp_rw [trussBarDeformedLength_eq]
      exact ((continuous_const.add (contDiff_trussNodalDispl _).continuous).sub
        (continuous_const.add (contDiff_trussNodalDispl _).continuous)).norm
    exact (hc.continuousAt.comp_of_eq (hcont_u l k.1.1) (hzero_u l k.1.1)).eventually
      (Ioi_mem_nhds (by
        rw [Function.comp_apply, hzero_u, trussBarDeformedLength_zero]
        exact trussInitialLength_pos b))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hevt_con.and hevt_len)
  let s : ℝ := r / 2
  obtain ⟨hstrict, hlen⟩ := hr_ball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]; linarith)
  exact ⟨s, half_pos hr_pos, hstrict, fun l k b ↦ (hlen l k b).ne'⟩

/-- Non-vacuity, feasibility, non-collapse, and LICQ witness for the Section 5.3 13-bar planar
truss at `trussInitialDesign`: for any `0 < dt` and horizon `(s_t, n_t)`, there exists
`0 < loadScale` such that `trussInitialDesign` is strictly stress- and buckling-feasible, has
strictly positive deformed bar lengths across the evaluation window, and satisfies LICQ for both
`trussDynProgram` and `trussFeslProgram`. -/
theorem trussInitialDesign_exists_pos_loadScale_feasible_hasLICQ {dt : ℝ} (hdt : 0 < dt)
    (s_t n_t : ℕ) :
    ∃ loadScale : ℝ, 0 < loadScale ∧
      (trussDynProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t).IsFeasible trussInitialDesign ∧
      (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t trussInitialDesign).IsFeasible
          trussInitialDesign ∧
      (trussDynProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t).HasLICQ trussInitialDesign ∧
      (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t trussInitialDesign).HasLICQ
          trussInitialDesign ∧
      (∀ (l : Fin 2) (k : TrussWindow s_t n_t) (b : Fin 13),
        trussBarDeformedLength b (trussNewmarkDispl trussYoungModulus trussDensity dt loadScale
          l k.1.1 trussInitialDesign) ≠ 0) := by
  let x₀ := trussInitialDesign
  have hx₀ : ∀ i : Fin 7, 0 < x₀ i := fun i ↦
    trussXMin_pos.trans_le (trussInitialDesign_mem_box i).1
  obtain ⟨s, hs_pos, hstrict, hnoncoll⟩ := exists_pos_loadScale_strict_trussCon hdt s_t n_t hx₀
  have hfeas_dyn : (trussDynProgram trussYoungModulus trussDensity trussSigmaMax dt s
      (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t).IsFeasible x₀ := by
    rw [trussDynProgram_def, dynResponseProgram_def, responseProgram_isFeasible_iff]
    exact ⟨fun m ↦ (hstrict m).le, trussInitialDesign_mem_box⟩
  have hK_unit : IsUnit (trussGlobalStiffness trussYoungModulus x₀) :=
    (posDef_trussGlobalStiffness trussYoungModulus_pos hx₀).isUnit
  have hfeas_fesl : (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt s
      (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t x₀).IsFeasible x₀ := by
    rw [trussFeslProgram_def, feslSubproblemProgram_isFeasible_iff _ _ _ _ _ hK_unit]
    simpa [trussDynProgram_def] using hfeas_dyn
  have hlicq_dyn : (trussDynProgram trussYoungModulus trussDensity trussSigmaMax dt s
      (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t).HasLICQ x₀ := by
    rw [trussDynProgram_def, dynResponseProgram_def]
    exact hasLICQ_responseProgram_of_strict_ineq _ _ _ _ _ hstrict fun i ↦ Or.inl (by
      rw [trussXMin_def, show x₀ i = 0.5 from trussInitialDesign_apply i]; norm_num)
  have hlicq_fesl : (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt s
      (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t x₀).HasLICQ x₀ :=
    (trussFeslProgram_hasLICQ_iff trussYoungModulus_pos trussDensity_pos trussSigmaMax_pos hdt
      s _ _ s_t n_t hx₀ hnoncoll).2 hlicq_dyn
  exact ⟨s, hs_pos, hfeas_dyn, hfeas_fesl, hlicq_dyn, hlicq_fesl, hnoncoll⟩

/-- Joint-hypothesis non-vacuity certificate for Section 5.3 at the lower box corner
$x^{\min} = (0.001, \dots, 0.001)$: for any `0 < dt` and horizon `(s_t, n_t)`, there exists
`0 < loadScale` such that `xMinVec` is feasible for both `trussDynProgram` and `trussFeslProgram`,
is a local minimizer of `trussFeslProgram ... xMinVec`, satisfies LICQ for both programs, and admits
a unique KKT multiplier pair `(μ, lam)` for both programs. -/
theorem trussDefault_exists_pos_loadScale_localMin_feasible_hasLICQ {dt : ℝ} (hdt : 0 < dt)
    (s_t n_t : ℕ) :
    ∃ loadScale : ℝ, 0 < loadScale ∧
      let xMinVec : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 fun _ : Fin 7 ↦ trussXMin
      (trussDynProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t).IsFeasible xMinVec ∧
      (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).IsFeasible xMinVec ∧
      IsLocalMinOn
        (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
          (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).obj
        (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
          (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).feasibleSet xMinVec ∧
      (trussDynProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t).HasLICQ xMinVec ∧
      (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).HasLICQ xMinVec ∧
      (∃! p : (Empty → ℝ) × ((((Fin 2 × Fin 13 × TrussWindow s_t n_t) ⊕
          (Fin 2 × Fin 13 × TrussWindow s_t n_t)) ⊕ (Fin 7 ⊕ Fin 7)) → ℝ),
        (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
          (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).IsKKTPoint
            xMinVec p.1 p.2 ∧
          (trussDynProgram trussYoungModulus trussDensity trussSigmaMax dt loadScale
            (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t).IsKKTPoint
            xMinVec p.1 p.2) := by
  let xMinVec : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 fun _ : Fin 7 ↦ trussXMin
  have hx₀ : ∀ i : Fin 7, 0 < xMinVec i := fun _ ↦ trussXMin_pos
  obtain ⟨s, hs_pos, hstrict, hnoncoll⟩ := exists_pos_loadScale_strict_trussCon hdt s_t n_t hx₀
  have hfeas_dyn : (trussDynProgram trussYoungModulus trussDensity trussSigmaMax dt s
      (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t).IsFeasible xMinVec := by
    rw [trussDynProgram_def, dynResponseProgram_def, responseProgram_isFeasible_iff]
    exact ⟨fun m ↦ (hstrict m).le, fun _ ↦ ⟨le_rfl, trussXMin_lt_trussXMax.le⟩⟩
  have hK_unit : IsUnit (trussGlobalStiffness trussYoungModulus xMinVec) :=
    (posDef_trussGlobalStiffness trussYoungModulus_pos hx₀).isUnit
  have hfeas_fesl : (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt s
      (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).IsFeasible xMinVec := by
    rw [trussFeslProgram_def, feslSubproblemProgram_isFeasible_iff _ _ _ _ _ hK_unit]
    simpa [trussDynProgram_def] using hfeas_dyn
  have hmin_on : IsMinOn (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt s
      (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).obj
      (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt s
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).feasibleSet xMinVec := by
    intro y hy
    rw [NonlinearProgram.mem_feasibleSet_iff, trussFeslProgram_def, feslSubproblemProgram_def,
      responseProgram_isFeasible_iff] at hy
    simp only [trussFeslProgram_def, feslSubproblemProgram_obj, trussVolumeObj_def,
      trussBarDiamVec_apply, Set.mem_ofPred_eq]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hyb : trussXMin ≤ y (trussBarGroup b) := (hy.2 (trussBarGroup b)).1
    have hxMin_eq : xMinVec (trussBarGroup b) = trussXMin := rfl
    have hsq : (xMinVec (trussBarGroup b)) ^ 2 ≤ (y (trussBarGroup b)) ^ 2 := by
      rw [hxMin_eq]; nlinarith [trussXMin_pos]
    have hc : 0 ≤ trussInitialLength b * (Real.pi / 4) :=
      mul_nonneg (trussInitialLength_pos b).le (div_nonneg Real.pi_pos.le (by norm_num))
    calc trussInitialLength b * (Real.pi * (xMinVec (trussBarGroup b)) ^ 2 / 4)
        = trussInitialLength b * (Real.pi / 4) * (xMinVec (trussBarGroup b)) ^ 2 := by ring
      _ ≤ trussInitialLength b * (Real.pi / 4) * (y (trussBarGroup b)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hc
      _ = trussInitialLength b * (Real.pi * (y (trussBarGroup b)) ^ 2 / 4) := by ring
  have hmin_fesl : IsLocalMinOn
      (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt s
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).obj
      (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt s
        (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).feasibleSet xMinVec :=
    hmin_on.isLocalMinOn
  have hlicq_dyn : (trussDynProgram trussYoungModulus trussDensity trussSigmaMax dt s
      (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t).HasLICQ xMinVec := by
    rw [trussDynProgram_def, dynResponseProgram_def]
    exact hasLICQ_responseProgram_of_strict_ineq _ _ _ _ _ hstrict
      (fun _ ↦ Or.inr trussXMin_lt_trussXMax)
  have hlicq_fesl : (trussFeslProgram trussYoungModulus trussDensity trussSigmaMax dt s
      (fun _ ↦ trussXMin) (fun _ ↦ trussXMax) s_t n_t xMinVec).HasLICQ xMinVec :=
    (trussFeslProgram_hasLICQ_iff trussYoungModulus_pos trussDensity_pos trussSigmaMax_pos hdt
      s _ _ s_t n_t hx₀ hnoncoll).2 hlicq_dyn
  exact ⟨s, hs_pos, hfeas_dyn, hfeas_fesl, hmin_fesl, hlicq_dyn, hlicq_fesl,
    existsUnique_trussDynKKT_of_isLocalMinOn_fesl trussYoungModulus_pos trussDensity_pos
      trussSigmaMax_pos trussSigmaMax_lt_trussYoungModulus hdt s (fun _ ↦ trussXMin_pos)
      s_t n_t hfeas_fesl hmin_fesl hlicq_fesl⟩

end TrussBenchmarks

end Papers.arxiv_2508_07222
