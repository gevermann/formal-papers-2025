module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Ziad Alkhoury, Guillaume
   Mercère, "On the equivalence between functionally affine LPV state-space representations and
   LFT models", arXiv:2505.14993, https://arxiv.org/abs/2505.14993. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14993.WordBounds

/-!
# Main Equivalence Theorems, Structural Identifiability, and Joint Non-Vacuity

Main equivalence theorems for Petreczky–Alkhoury–Mercère (*On the equivalence between
functionally affine LPV state-space representations and LFT models*, `arXiv:2505.14993`):

1. **Behavioral trajectory equivalence** (`th:FALPVtoLFT:part0`): existence, uniqueness, and
   converse input-output correspondence between AF-LPV trajectories with zero initial state and
   feedback solutions of `falpvToLFT sys M_psi`.
2. **Input-output and formal IO equivalence** (`th:FALPVtoLFT:part1`), plus isomorphism invariance
   with respect to the choice of minimal auxiliary realization `M_psi`.
3. **Preservation of reachability, observability, and minimality** (`th:FALPVtoLFT:part2`), and the
   isomorphism equivalence between minimal AF-LPV and associated LFT models.
4. **Structural minimality and structural identifiability** (`rem:related`): equivalence under
   FALPV-to-LFT parametrization, and the characterization via absence of distinct isomorphisms.
5. **Joint non-vacuity witness**: concrete 2-state AF-LPV realization over `UnitHyperCube (Fin 1)`
   satisfying all hypotheses of the main equivalence theorems simultaneously.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_14993

open RobustControl Dynamics
open scoped Matrix

universe u v

/-! ### 1. Behavioral trajectory equivalence (`th:FALPVtoLFT:part0`) -/

section Part0

private lemma B_mulVec_elim {ι : Type*} {S_bar : ι → Type*} {X U Y : Type*}
    [Fintype X] [Fintype U] (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
    (x : X → ℝ) (u : U → ℝ) :
    M_psi.B *ᵥ Sum.elim x u = mathcalGx M_psi *ᵥ x + mathcalGu M_psi *ᵥ u := by
  ext q; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, mathcalGx_apply, mathcalGu_apply]

private lemma C_mulVec_inl {ι : Type*} {S_bar : ι → Type*} {X U Y : Type*}
    [Fintype ι] [∀ i, Fintype (S_bar i)] (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
    (v : (Σ i, S_bar i) → ℝ) (a : X) :
    (M_psi.C *ᵥ v) (Sum.inl a) = (mathcalHx M_psi *ᵥ v) a := by
  simp only [Matrix.mulVec, dotProduct, mathcalHx_apply]

private lemma C_mulVec_inr {ι : Type*} {S_bar : ι → Type*} {X U Y : Type*}
    [Fintype ι] [∀ i, Fintype (S_bar i)] (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
    (v : (Σ i, S_bar i) → ℝ) (b : Y) :
    (M_psi.C *ᵥ v) (Sum.inr b) = (mathcalHy M_psi *ᵥ v) b := by
  simp only [Matrix.mulVec, dotProduct, mathcalHy_apply]

private lemma sysBlockMatrix_mulVec_elim_inl {P Ψ X U Y : Type*} [Fintype X] [Fintype U]
    (sys : AffineLPV P Ψ X U Y ℝ) (l : Option Ψ) (x : X → ℝ) (u : U → ℝ) (a : X) :
    (sysBlockMatrix sys l *ᵥ Sum.elim x u) (Sum.inl a) = (sys.A l *ᵥ x + sys.B l *ᵥ u) a := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, sysBlockMatrix_inl_inl, sysBlockMatrix_inl_inr]

private lemma sysBlockMatrix_mulVec_elim_inr {P Ψ X U Y : Type*} [Fintype X] [Fintype U]
    (sys : AffineLPV P Ψ X U Y ℝ) (l : Option Ψ) (x : X → ℝ) (u : U → ℝ) (b : Y) :
    (sysBlockMatrix sys l *ᵥ Sum.elim x u) (Sum.inr b) = (sys.C l *ᵥ x + sys.D l *ᵥ u) b := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, sysBlockMatrix_inr_inl, sysBlockMatrix_inr_inr]

private lemma part0_z_eq_iff {ι : Type*} {S_bar : ι → Type*} {X U Y : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
    [Fintype X] [Fintype U] (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
    (p : UnitHyperCube ι) (hunit : IsUnit (1 - M_psi.A * deltaConst S_bar p.1))
    (x : X → ℝ) (z : (Σ i, S_bar i) → ℝ) (u : U → ℝ) :
    (z = mathcalGx M_psi *ᵥ x + M_psi.A *ᵥ (deltaConst S_bar p.1 *ᵥ z) +
        mathcalGu M_psi *ᵥ u) ↔
      z = (1 - M_psi.A * deltaConst S_bar p.1)⁻¹ *ᵥ (M_psi.B *ᵥ Sum.elim x u) := by
  let K : Matrix (Σ i, S_bar i) (Σ i, S_bar i) ℝ := 1 - M_psi.A * deltaConst S_bar p.1
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hunit
  have hKz : K *ᵥ z = z - M_psi.A *ᵥ (deltaConst S_bar p.1 *ᵥ z) := by
    dsimp only [K]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have h1 : (z = mathcalGx M_psi *ᵥ x + M_psi.A *ᵥ (deltaConst S_bar p.1 *ᵥ z) +
      mathcalGu M_psi *ᵥ u) ↔ K *ᵥ z = M_psi.B *ᵥ Sum.elim x u := by
    rw [hKz, B_mulVec_elim]; constructor <;> intro h
    · nth_rw 1 [h]; abel
    · calc z = (z - M_psi.A *ᵥ (deltaConst S_bar p.1 *ᵥ z)) +
            M_psi.A *ᵥ (deltaConst S_bar p.1 *ᵥ z) := by abel
        _ = (mathcalGx M_psi *ᵥ x + mathcalGu M_psi *ᵥ u) +
            M_psi.A *ᵥ (deltaConst S_bar p.1 *ᵥ z) := by rw [h]
        _ = _ := by abel
  rw [h1]; constructor <;> intro h
  · calc z = (K⁻¹ * K) *ᵥ z := by rw [Matrix.nonsing_inv_mul K hdet, Matrix.one_mulVec]
      _ = K⁻¹ *ᵥ (K *ᵥ z) := (Matrix.mulVec_mulVec z K⁻¹ K).symm
      _ = _ := by rw [h]
  · calc K *ᵥ z = K *ᵥ (K⁻¹ *ᵥ (M_psi.B *ᵥ Sum.elim x u)) := by rw [h]
      _ = (K * K⁻¹) *ᵥ (M_psi.B *ᵥ Sum.elim x u) := Matrix.mulVec_mulVec _ K K⁻¹
      _ = M_psi.B *ᵥ Sum.elim x u := by rw [Matrix.mul_nonsing_inv K hdet, Matrix.one_mulVec]

private lemma part0_feedback_eval {ι : Type*} {S S_bar : ι → Type*} {Ψ X U Y : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Fintype Ψ] [Fintype X] [Fintype U]
    [Finite Y] {ψ : UnitHyperCube ι → Ψ → ℝ} {M : DiscreteLFT ι S (Fin 1) Ψ ℝ}
    (hM : IsPsiRealization ψ M) {sys : AffineLPV (UnitHyperCube ι) Ψ X U Y ℝ}
    (hbasis : sys.basis = fun l p ↦ ψ p l)
    {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ} (hS_psi : M_psi.IsStable)
    (hIO_psi : M_psi.formalIO = tildeS_Sigma M sys) (p : UnitHyperCube ι)
    (x : X → ℝ) (u : U → ℝ) :
    let z := (1 - M_psi.A * deltaConst S_bar p.1)⁻¹ *ᵥ (M_psi.B *ᵥ Sum.elim x u)
    (sys.A none *ᵥ x + mathcalHx M_psi *ᵥ (deltaConst S_bar p.1 *ᵥ z) + sys.B none *ᵥ u =
        sys.matA p *ᵥ x + sys.matB p *ᵥ u) ∧
      (sys.C none *ᵥ x + mathcalHy M_psi *ᵥ (deltaConst S_bar p.1 *ᵥ z) + sys.D none *ᵥ u =
        sys.matC p *ᵥ x + sys.matD p *ᵥ u) := by
  intro z
  have hD_psi : M_psi.D = 0 := by
    rw [← M_psi.formalIO_nil, congrFun hIO_psi [], tildeS_Sigma_nil hM.D_eq_zero sys]
  have hev := (minimalStablePsiLFT_evalConst hM sys hS_psi hIO_psi p).2
  have h_prod : M_psi.C * deltaConst S_bar p.1 * (1 - M_psi.A * deltaConst S_bar p.1)⁻¹ *
      M_psi.B = ∑ l : Ψ, sys.basis l p • sysBlockMatrix sys (some l) := by
    rw [DiscreteLFT.evalConst_def, hD_psi, zero_add] at hev
    rw [hev]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hbasis]
  have h_sum : ((∑ l : Ψ, sys.basis l p • sysBlockMatrix sys (some l)) *ᵥ Sum.elim x u) =
      ∑ l : Ψ, sys.basis l p • (sysBlockMatrix sys (some l) *ᵥ Sum.elim x u) := by
    rw [Matrix.sum_mulVec]; exact Finset.sum_congr rfl fun l _ ↦ Matrix.smul_mulVec _ _ _
  constructor
  · ext a
    have ha : (mathcalHx M_psi *ᵥ (deltaConst S_bar p.1 *ᵥ z)) a =
        ((∑ l : Ψ, sys.basis l p • sysBlockMatrix sys (some l)) *ᵥ Sum.elim x u) (Sum.inl a) := by
      dsimp only [z]
      rw [← C_mulVec_inl, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h_prod]
    rw [Pi.add_apply, Pi.add_apply, ha, h_sum, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, sysBlockMatrix_mulVec_elim_inl, Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib, sys.matA_def p, sys.matB_def p]
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring
  · ext b
    have hb : (mathcalHy M_psi *ᵥ (deltaConst S_bar p.1 *ᵥ z)) b =
        ((∑ l : Ψ, sys.basis l p • sysBlockMatrix sys (some l)) *ᵥ Sum.elim x u) (Sum.inr b) := by
      dsimp only [z]
      rw [← C_mulVec_inr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h_prod]
    rw [Pi.add_apply, Pi.add_apply, hb, h_sum, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, sysBlockMatrix_mulVec_elim_inr, Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib, sys.matC_def p, sys.matD_def p]
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring

section Part0Thms
variable {ι Ψ U Y : Type*} {S : ι → Type*} {X : Type u} {S_bar : ι → Type u}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Fintype Ψ] [Fintype X] [Fintype U]
  [Finite Y] {ψ : UnitHyperCube ι → Ψ → ℝ} {M : DiscreteLFT ι S (Fin 1) Ψ ℝ}
  (hM : IsPsiRealization ψ M) (sys : AffineLPV (UnitHyperCube ι) Ψ X U Y ℝ)
  (hbasis : sys.basis = fun l p ↦ ψ p l) {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
  (hS_psi : M_psi.IsStable) (hIO_psi : M_psi.formalIO = tildeS_Sigma M sys)

include hM hbasis hS_psi hIO_psi

/-- Partitioned unique LFT feedback solution for any zero-initialized trajectory of `sys`. -/
theorem falpvToLFT_part0_partitioned
    {p : ℕ → UnitHyperCube ι} {x : ℕ → X → ℝ} {y : ℕ → Y → ℝ} {u : ℕ → U → ℝ}
    (htraj : sys.IsTrajectory x y u p ∧ x 0 = 0) :
    ∃! z_tilde : ℕ → (Σ i : ι, S_bar i) → ℝ, IsLFTSolution sys M_psi p x z_tilde y u := by
  let z_tilde : ℕ → (Σ i : ι, S_bar i) → ℝ :=
    fun t ↦ (1 - M_psi.A * deltaConst S_bar (p t).1)⁻¹ *ᵥ (M_psi.B *ᵥ Sum.elim (x t) (u t))
  have hunit : ∀ t, IsUnit (1 - M_psi.A * deltaConst S_bar (p t).1) :=
    fun t ↦ (minimalStablePsiLFT_evalConst hM sys hS_psi hIO_psi (p t)).1
  have htr := (sys.isTrajectory_def x y u p).mp htraj.1
  refine ⟨z_tilde, (isLFTSolution_iff sys M_psi p x z_tilde y u).mpr
    ⟨htraj.2, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩, fun z' hz' ↦ ?_⟩
  · rw [(part0_feedback_eval hM hbasis hS_psi hIO_psi (p t) (x t) (u t)).1, htr.1 t]
  · exact (part0_z_eq_iff M_psi (p t) (hunit t) (x t) (z_tilde t) (u t)).mpr rfl
  · rw [(part0_feedback_eval hM hbasis hS_psi hIO_psi (p t) (x t) (u t)).2, htr.2 t]
  · funext t; have hsol' := (isLFTSolution_iff sys M_psi p x z' y u).mp hz'
    exact (part0_z_eq_iff M_psi (p t) (hunit t) (x t) (z' t) (u t)).mp (hsol'.2.2.1 t)

/-- Unique general LFT solution for `(falpvToLFT sys M_psi)` corresponding to a zero-initialized
AF-LPV trajectory `(x, y, u, p)`. -/
theorem falpvToLFT_part0_unique_sol
    {p : ℕ → UnitHyperCube ι} {x : ℕ → X → ℝ} {y : ℕ → Y → ℝ} {u : ℕ → U → ℝ}
    (htraj : sys.IsTrajectory x y u p ∧ x 0 = 0) :
    ∃! z : ℕ → (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ,
      IsGeneralLFTSolution (falpvToLFT sys M_psi) p z y u ∧
        shiftBack (fun s x' ↦ z s ⟨none, x'⟩) = x := by
  obtain ⟨z_tilde, hz_tilde, huniq⟩ :=
    falpvToLFT_part0_partitioned hM sys hbasis hS_psi hIO_psi htraj
  let z := combineLFTSignal (fun t ↦ x (t + 1)) z_tilde
  have hz_none : (fun s x' ↦ z s ⟨none, x'⟩) = fun t ↦ x (t + 1) := by
    ext t a; exact combineLFTSignal_none _ _ t a
  have hx_shift : shiftBack (fun s x' ↦ z s ⟨none, x'⟩) = x := by
    rw [hz_none]; ext t a; exact congrFun (shiftBack_succ_eq_self_of_zero htraj.2 t) a
  refine ⟨z, ⟨(isGeneralLFTSolution_combine_iff sys M_psi p htraj.2 z_tilde y u).mpr hz_tilde,
    hx_shift⟩, fun z' ⟨hz', hshift'⟩ ↦ ?_⟩
  have hsol' := (isGeneralLFTSolution_falpvToLFT_iff sys M_psi p z' y u).mp hz'
  rw [hshift'] at hsol'
  have hz'_some : (fun s q ↦ z' s ⟨some q.1, q.2⟩) = z_tilde := huniq _ hsol'
  funext t ⟨k, a⟩; cases k with
  | none =>
    dsimp only [z]; rw [combineLFTSignal_none]
    have hs := congrFun (congrFun hshift' (t + 1)) a; rwa [shiftBack_succ] at hs
  | some i =>
    dsimp only [z]; rw [combineLFTSignal_some]; exact congrFun (congrFun hz'_some t) ⟨i, a⟩

/-- Converse behavioral trajectory recovery from any general LFT solution of
`falpvToLFT sys M_psi`. -/
theorem falpvToLFT_part0_converse
    {p : ℕ → UnitHyperCube ι} {z : ℕ → (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ}
    {y : ℕ → Y → ℝ} {u : ℕ → U → ℝ}
    (hsol : IsGeneralLFTSolution (falpvToLFT sys M_psi) p z y u) :
    let x := shiftBack (fun s x' ↦ z s ⟨none, x'⟩)
    x 0 = 0 ∧ sys.IsTrajectory x y u p ∧ y = sys.ioMap u p := by
  intro x
  have hp := (isGeneralLFTSolution_falpvToLFT_iff sys M_psi p z y u).mp hsol
  have hpf := (isLFTSolution_iff sys M_psi p x _ y u).mp hp
  have hunit : ∀ t, IsUnit (1 - M_psi.A * deltaConst S_bar (p t).1) :=
    fun t ↦ (minimalStablePsiLFT_evalConst hM sys hS_psi hIO_psi (p t)).1
  have hz_eq : ∀ t, (fun q ↦ z t ⟨some q.1, q.2⟩) =
      (1 - M_psi.A * deltaConst S_bar (p t).1)⁻¹ *ᵥ (M_psi.B *ᵥ Sum.elim (x t) (u t)) :=
    fun t ↦ (part0_z_eq_iff M_psi (p t) (hunit t) (x t) _ (u t)).mp (hpf.2.2.1 t)
  have htraj : sys.IsTrajectory x y u p := by
    rw [sys.isTrajectory_def]; refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hxt := hpf.2.1 t; rw [hz_eq t] at hxt
      rwa [(part0_feedback_eval hM hbasis hS_psi hIO_psi (p t) (x t) (u t)).1] at hxt
    · have hyt := hpf.2.2.2 t; rw [hz_eq t] at hyt
      rwa [(part0_feedback_eval hM hbasis hS_psi hIO_psi (p t) (x t) (u t)).2] at hyt
  exact ⟨hpf.1, htraj, ((sys.isTrajectory_zero_init_iff x y u p).mp ⟨htraj, hpf.1⟩).2⟩

/-- Input-output behavioral equivalence between `sys` and `falpvToLFT sys M_psi` along all
scheduling trajectories `p : ℕ → UnitHyperCube ι`. -/
theorem falpvToLFT_part0_behavioral_iff
    (p : ℕ → UnitHyperCube ι) (y : ℕ → Y → ℝ) (u : ℕ → U → ℝ) :
    (∃ z : ℕ → (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ,
        IsGeneralLFTSolution (falpvToLFT sys M_psi) p z y u) ↔ y = sys.ioMap u p := by
  constructor
  · rintro ⟨z, hz⟩; exact (falpvToLFT_part0_converse hM sys hbasis hS_psi hIO_psi hz).2.2
  · intro hy
    have htraj : sys.IsTrajectory (sys.stateTraj 0 u p) y u p ∧ sys.stateTraj 0 u p 0 = 0 :=
      (sys.isTrajectory_zero_init_iff (sys.stateTraj 0 u p) y u p).mpr ⟨rfl, hy⟩
    obtain ⟨z, ⟨hz, _⟩, _⟩ := falpvToLFT_part0_unique_sol hM sys hbasis hS_psi hIO_psi htraj
    exact ⟨z, hz⟩

/-- Unconditional uniqueness of the general LFT solution realizing `sys.ioMap u p`. -/
theorem falpvToLFT_part0_unique_ioMap (p : ℕ → UnitHyperCube ι) (u : ℕ → U → ℝ) :
    ∃! z : ℕ → (Σ k : Option ι, falpvStateFam X S_bar k) → ℝ,
      IsGeneralLFTSolution (falpvToLFT sys M_psi) p z (sys.ioMap u p) u := by
  have htraj : sys.IsTrajectory (sys.stateTraj 0 u p) (sys.ioMap u p) u p ∧
      sys.stateTraj 0 u p 0 = 0 := (sys.isTrajectory_zero_init_iff _ _ _ _).mpr ⟨rfl, rfl⟩
  obtain ⟨z, ⟨hz, _⟩, huniq⟩ := falpvToLFT_part0_unique_sol hM sys hbasis hS_psi hIO_psi htraj
  refine ⟨z, hz, fun z' hz' ↦ huniq z' ⟨hz', ?_⟩⟩
  have hconv := falpvToLFT_part0_converse hM sys hbasis hS_psi hIO_psi hz'
  exact ((sys.isTrajectory_zero_init_iff _ _ _ _).mp ⟨hconv.2.1, hconv.1⟩).1
end Part0Thms

end Part0

/-! ### 2. Input-output equivalence (`th:FALPVtoLFT:part1`) and `IsIso` choice invariance -/

section Part1

private lemma tildeS_Sigma_congr_formalIO {ι P Ψ X U Y : Type*} {S₁ S₂ : ι → Type v}
    [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (S₁ i)] [∀ i, Fintype (S₁ i)]
    [∀ i, DecidableEq (S₂ i)] [∀ i, Fintype (S₂ i)] [Fintype Ψ]
    {M₁ : DiscreteLFT ι S₁ (Fin 1) Ψ ℝ} {M₂ : DiscreteLFT ι S₂ (Fin 1) Ψ ℝ}
    (hM_eq : M₁.formalIO = M₂.formalIO) (sys : AffineLPV P Ψ X U Y ℝ) :
    tildeS_Sigma M₁ sys = tildeS_Sigma M₂ sys := by funext ν; simp only [tildeS_Sigma_def, hM_eq]

private lemma tildeS_D_congr_formalIO {ι P Ψ X U Y : Type*} {S₁ S₂ : ι → Type v}
    [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (S₁ i)] [∀ i, Fintype (S₁ i)]
    [∀ i, DecidableEq (S₂ i)] [∀ i, Fintype (S₂ i)] [Fintype Ψ]
    {M₁ : DiscreteLFT ι S₁ (Fin 1) Ψ ℝ} {M₂ : DiscreteLFT ι S₂ (Fin 1) Ψ ℝ}
    (hM_eq : M₁.formalIO = M₂.formalIO) (sys : AffineLPV P Ψ X U Y ℝ) :
    tildeS_D M₁ sys = tildeS_D M₂ sys := by funext ν; simp only [tildeS_D_def, hM_eq]

/-- Forward direction of `th:FALPVtoLFT:part1`: input-output equivalence of AF-LPV models
implies formal IO equivalence of their associated LFTs whenever `M₁.formalIO = M₂.formalIO`. -/
theorem falpvToLFT_part1_forward {ι Ψ U Y : Type*} {S₁ S₂ : ι → Type v} {X₁ : Type u}
    {S_bar₁ : ι → Type u} {X₂ : Type u} {S_bar₂ : ι → Type u} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)] [∀ i, Fintype (S₂ i)]
    [∀ i, DecidableEq (S₂ i)] [Fintype Ψ] [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] [∀ i, Fintype (S_bar₁ i)] [∀ i, DecidableEq (S_bar₁ i)]
    [∀ i, Fintype (S_bar₂ i)] [∀ i, DecidableEq (S_bar₂ i)] [Fintype U]
    (ψ : UnitHyperCube ι → Ψ → ℝ) (sys₁ : AffineLPV (UnitHyperCube ι) Ψ X₁ U Y ℝ)
    (sys₂ : AffineLPV (UnitHyperCube ι) Ψ X₂ U Y ℝ) (hbasis₁ : sys₁.basis = fun l p ↦ ψ p l)
    (hbasis₂ : sys₂.basis = fun l p ↦ ψ p l) (hli : LinearIndependent ℝ sys₁.augBasis)
    {M₁ : DiscreteLFT ι S₁ (Fin 1) Ψ ℝ} {M₂ : DiscreteLFT ι S₂ (Fin 1) Ψ ℝ}
    (hM_eq : M₁.formalIO = M₂.formalIO) {M_psi₁ : DiscreteLFT ι S_bar₁ (X₁ ⊕ U) (X₁ ⊕ Y) ℝ}
    {M_psi₂ : DiscreteLFT ι S_bar₂ (X₂ ⊕ U) (X₂ ⊕ Y) ℝ}
    (hIO₁ : M_psi₁.formalIO = tildeS_Sigma M₁ sys₁)
    (hIO₂ : M_psi₂.formalIO = tildeS_Sigma M₂ sys₂) (hio : sys₁.IsIOEquivalent sys₂) :
    (falpvToLFT sys₁ M_psi₁).formalIO = (falpvToLFT sys₂ M_psi₂).formalIO := by
  obtain ⟨hD, hMarkov⟩ :=
    (sys₁.isIOEquivalent_iff_markov sys₂ (hbasis₁.trans hbasis₂.symm) hli).mp hio
  have hIO₂' : M_psi₂.formalIO = tildeS_Sigma M₁ sys₂ :=
    hIO₂.trans (tildeS_Sigma_congr_formalIO hM_eq sys₂).symm
  funext w; by_cases hw : (none : Option ι) ∈ w
  · obtain ⟨words, c, hc⟩ := falpvToLFT_lemma3_formalIO M₁ hw
    rw [hc hIO₁, hc hIO₂']
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    have hmv := hMarkov v i j
    rw [AffineLPV.markovParam_def, AffineLPV.markovParam_def] at hmv; rw [hmv]
  · obtain ⟨v, rfl, _⟩ := (wordDecomp_none_not_mem w).mp hw
    by_cases hv : v = []
    · subst hv; rw [List.map_nil, DiscreteLFT.formalIO_nil, DiscreteLFT.formalIO_nil,
        falpvToLFT_D, falpvToLFT_D, hD none]
    · rw [falpvToLFT_formalIO_some hIO₁ hv, falpvToLFT_formalIO_some hIO₂ hv,
        ← tildeS_D_congr_formalIO hM_eq sys₂, tildeS_D_def, tildeS_D_def]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hD (some l)]

/-- Backward direction of `th:FALPVtoLFT:part1`: formal IO equivalence of `falpvToLFT` models
implies input-output equivalence of the underlying AF-LPV models, without requiring
`M₁.formalIO = M₂.formalIO`. -/
theorem falpvToLFT_part1_backward {ι Ψ U Y : Type*} {S₁ S₂ : ι → Type v} {X₁ : Type u}
    {S_bar₁ : ι → Type u} {X₂ : Type u} {S_bar₂ : ι → Type u} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)] [∀ i, Fintype (S₂ i)]
    [∀ i, DecidableEq (S₂ i)] [Fintype Ψ] [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] [∀ i, Fintype (S_bar₁ i)] [∀ i, DecidableEq (S_bar₁ i)]
    [∀ i, Fintype (S_bar₂ i)] [∀ i, DecidableEq (S_bar₂ i)] [Fintype U] [Finite Y]
    (ψ : UnitHyperCube ι → Ψ → ℝ) (sys₁ : AffineLPV (UnitHyperCube ι) Ψ X₁ U Y ℝ)
    (sys₂ : AffineLPV (UnitHyperCube ι) Ψ X₂ U Y ℝ) (hbasis₁ : sys₁.basis = fun l p ↦ ψ p l)
    (hbasis₂ : sys₂.basis = fun l p ↦ ψ p l) (hli : LinearIndependent ℝ sys₁.augBasis)
    {M₁ : DiscreteLFT ι S₁ (Fin 1) Ψ ℝ} {M₂ : DiscreteLFT ι S₂ (Fin 1) Ψ ℝ}
    (hM₁ : IsPsiRealization ψ M₁) (hM₂ : IsPsiRealization ψ M₂)
    {M_psi₁ : DiscreteLFT ι S_bar₁ (X₁ ⊕ U) (X₁ ⊕ Y) ℝ}
    {M_psi₂ : DiscreteLFT ι S_bar₂ (X₂ ⊕ U) (X₂ ⊕ Y) ℝ}
    (hS₁ : M_psi₁.IsStable) (hS₂ : M_psi₂.IsStable)
    (hIO₁ : M_psi₁.formalIO = tildeS_Sigma M₁ sys₁)
    (hIO₂ : M_psi₂.formalIO = tildeS_Sigma M₂ sys₂)
    (hfio : (falpvToLFT sys₁ M_psi₁).formalIO = (falpvToLFT sys₂ M_psi₂).formalIO) :
    sys₁.IsIOEquivalent sys₂ := by
  classical
  have hli_psi : LinearIndependent ℝ (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l)) := by
    have haug : sys₁.augBasis = Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l) := by
      rw [sys₁.augBasis_def, hbasis₁]
    rwa [← haug]
  refine AffineLPV.isIOEquivalent_of_markovParam_eq (hbasis₁.trans hbasis₂.symm)
    (fun l ↦ ?_) (fun v i j ↦ ?_)
  · obtain ⟨S, α, _, hlim⟩ := falpvToLFT_lemma5_D ψ hli_psi l
    have h1 := hlim hM₁ hbasis₁ hS₁ hIO₁; have h2 := hlim hM₂ hbasis₂ hS₂ hIO₂
    rw [hfio] at h1; exact tendsto_nhds_unique h1 h2
  · obtain ⟨S, α, _, hlim⟩ := falpvToLFT_lemma5_markov ψ hli_psi v i j
    have h1 := hlim hM₁ hbasis₁ hS₁ hIO₁; have h2 := hlim hM₂ hbasis₂ hS₂ hIO₂
    rw [hfio] at h1; rw [AffineLPV.markovParam_def, AffineLPV.markovParam_def]
    exact tendsto_nhds_unique h1 h2

/-- Full equivalence `th:FALPVtoLFT:part1` for a shared realization `M` of `ψ`. -/
theorem falpvToLFT_part1 {ι Ψ U Y : Type*} {S : ι → Type v} {X₁ : Type u}
    {S_bar₁ : ι → Type u} {X₂ : Type u} {S_bar₂ : ι → Type u} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype Ψ] [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] [∀ i, Fintype (S_bar₁ i)] [∀ i, DecidableEq (S_bar₁ i)]
    [∀ i, Fintype (S_bar₂ i)] [∀ i, DecidableEq (S_bar₂ i)] [Fintype U] [Finite Y]
    (ψ : UnitHyperCube ι → Ψ → ℝ) {M : DiscreteLFT ι S (Fin 1) Ψ ℝ}
    (hM : IsPsiRealization ψ M) (sys₁ : AffineLPV (UnitHyperCube ι) Ψ X₁ U Y ℝ)
    (sys₂ : AffineLPV (UnitHyperCube ι) Ψ X₂ U Y ℝ) (hbasis₁ : sys₁.basis = fun l p ↦ ψ p l)
    (hbasis₂ : sys₂.basis = fun l p ↦ ψ p l) (hli : LinearIndependent ℝ sys₁.augBasis)
    {M_psi₁ : DiscreteLFT ι S_bar₁ (X₁ ⊕ U) (X₁ ⊕ Y) ℝ}
    {M_psi₂ : DiscreteLFT ι S_bar₂ (X₂ ⊕ U) (X₂ ⊕ Y) ℝ}
    (hS₁ : M_psi₁.IsStable) (hS₂ : M_psi₂.IsStable)
    (hIO₁ : M_psi₁.formalIO = tildeS_Sigma M sys₁)
    (hIO₂ : M_psi₂.formalIO = tildeS_Sigma M sys₂) :
    sys₁.IsIOEquivalent sys₂ ↔
      (falpvToLFT sys₁ M_psi₁).formalIO = (falpvToLFT sys₂ M_psi₂).formalIO :=
  ⟨falpvToLFT_part1_forward ψ sys₁ sys₂ hbasis₁ hbasis₂ hli rfl hIO₁ hIO₂,
    falpvToLFT_part1_backward ψ sys₁ sys₂ hbasis₁ hbasis₂ hli hM hM hS₁ hS₂ hIO₁ hIO₂⟩

/-- Two minimal auxiliary realizations `M_psi₁`, `M_psi₂` with `M_psi₁.formalIO = M_psi₂.formalIO`
yield isomorphic associated LFTs `falpvToLFT sys M_psi₁` and `falpvToLFT sys M_psi₂`. -/
theorem falpvToLFT_isIso_of_aux_formalIO_eq {ι P Ψ U Y : Type*} {X : Type u}
    {S_bar₁ : ι → Type u} {S_bar₂ : ι → Type u} [Fintype ι] [DecidableEq ι] [Fintype X]
    [DecidableEq X] [∀ i, Fintype (S_bar₁ i)] [∀ i, DecidableEq (S_bar₁ i)]
    [∀ i, Fintype (S_bar₂ i)] [∀ i, DecidableEq (S_bar₂ i)] [Finite U]
    (sys : AffineLPV P Ψ X U Y ℝ) (M_psi₁ : DiscreteLFT ι S_bar₁ (X ⊕ U) (X ⊕ Y) ℝ)
    (M_psi₂ : DiscreteLFT ι S_bar₂ (X ⊕ U) (X ⊕ Y) ℝ) (hmin₁ : M_psi₁.IsMinimal)
    (hmin₂ : M_psi₂.IsMinimal) (hIO : M_psi₁.formalIO = M_psi₂.formalIO) :
    (falpvToLFT sys M_psi₁).IsIso (falpvToLFT sys M_psi₂) := by
  obtain ⟨T, Tinv, hinvL, hinvR, hA, hB, hC, _⟩ :=
    (DiscreteLFT.isIso_iff M_psi₁ M_psi₂).mp
      (DiscreteLFT.isIso_of_isMinimal_of_formalIO_eq hmin₁ hmin₂ hIO)
  let T' : ∀ k : Option ι, Matrix (falpvStateFam X S_bar₂ k) (falpvStateFam X S_bar₁ k) ℝ :=
    fun k ↦ match k with | none => 1 | some i => T i
  let Tinv' : ∀ k : Option ι, Matrix (falpvStateFam X S_bar₁ k) (falpvStateFam X S_bar₂ k) ℝ :=
    fun k ↦ match k with | none => 1 | some i => Tinv i
  refine (DiscreteLFT.isIso_iff _ _).mpr ⟨T', Tinv', fun k ↦ ?_, fun k ↦ ?_, fun k₁ k₂ ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_, by rw [falpvToLFT_D, falpvToLFT_D]⟩
  · cases k with | none => simp [T', Tinv'] | some i => exact hinvL i
  · cases k with | none => simp [T', Tinv'] | some i => exact hinvR i
  · cases k₁ with
    | none => cases k₂ with
      | none => simp [T']
      | some j =>
        simp only [T', falpvToLFT_blockA_none_some, Matrix.one_mul]; ext x b
        have hce := congrFun (congrFun (hC j) (Sum.inl x)) b
        simpa [mathcalHxBlock_apply, DiscreteLFT.blockC_apply, Matrix.mul_apply] using hce
    | some i => cases k₂ with
      | none =>
        simp only [T', falpvToLFT_blockA_some_none, Matrix.mul_one]; ext a x
        have hbe := congrFun (congrFun (hB i) a) (Sum.inl x)
        simpa [mathcalGxBlock_apply, DiscreteLFT.blockB_apply, Matrix.mul_apply] using hbe
      | some j => simpa [T'] using hA i j
  · cases k with | none => simp [T'] | some j =>
      simp only [T', falpvToLFT_blockB_some]; ext a u
      have hbe := congrFun (congrFun (hB j) a) (Sum.inr u)
      simpa [mathcalGuBlock_apply, DiscreteLFT.blockB_apply, Matrix.mul_apply] using hbe
  · cases k with | none => simp [T'] | some i =>
      simp only [T', falpvToLFT_blockC_some]; ext y b
      have hce := congrFun (congrFun (hC i) (Sum.inr y)) b
      simpa [mathcalHyBlock_apply, DiscreteLFT.blockC_apply, Matrix.mul_apply] using hce

end Part1

/-! ### 3. Preservation of reachability, observability, minimality, and isomorphism -/

section Part2

private lemma affineLPV_isReachable_iff_forall_vecMul_eq_zero {P Ψ X U Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype U] (sys : AffineLPV P Ψ X U Y ℝ) :
    sys.IsReachable ↔ ∀ v : X → ℝ,
      (∀ (w : List (Option Ψ)) (j : Option Ψ), v ᵥ* (wordMat sys.A w * sys.B j) = 0) → v = 0 := by
  classical
  rw [sys.isReachable_iff]; constructor
  · intro htop v hv
    let K : Submodule ℝ (X → ℝ) :=
      { carrier := {x | v ⬝ᵥ x = 0}
        add_mem' := fun hx hy ↦ by
          change v ⬝ᵥ _ = 0; change v ⬝ᵥ _ = 0 at hx hy; rw [dotProduct_add, hx, hy, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c _ hx ↦ by
          change v ⬝ᵥ _ = 0; change v ⬝ᵥ _ = 0 at hx; rw [dotProduct_smul, hx, smul_zero] }
    have hle : sys.reachSubmodule ≤ K := by
      rw [sys.reachSubmodule_def, iSup₂_le_iff]
      rintro w j _ ⟨u, rfl⟩; change v ⬝ᵥ ((wordMat sys.A w * sys.B j) *ᵥ u) = 0
      rw [Matrix.dotProduct_mulVec, hv w j, zero_dotProduct]
    have hdot : v ⬝ᵥ v = 0 := hle (htop ▸ Submodule.mem_top)
    ext x; exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp hdot x
        (Finset.mem_univ x))
  · intro h; by_contra hne
    obtain ⟨f, hf0, hker⟩ :=
      Submodule.exists_le_ker_of_lt_top sys.reachSubmodule (lt_top_iff_ne_top.mpr hne)
    let v : X → ℝ := fun i ↦ f (Pi.single i 1)
    have hrep : ∀ y : X → ℝ, f y = v ⬝ᵥ y := fun y ↦ by
      have hy : y = ∑ i : X, y i • Pi.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      nth_rw 1 [hy]; rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, v, mul_comm (v _)]
    have hv0 : v = 0 := h v fun w j ↦ by
      ext u
      have hmem : (wordMat sys.A w * sys.B j) *ᵥ Pi.single u (1 : ℝ) ∈ sys.reachSubmodule := by
        rw [sys.reachSubmodule_def]
        exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem j ⟨Pi.single u 1, rfl⟩)
      have hfmem := hker hmem; rw [LinearMap.mem_ker, hrep, Matrix.dotProduct_mulVec] at hfmem
      simpa [dotProduct, Pi.single_apply] using hfmem
    exact hf0 (LinearMap.ext fun y ↦ by rw [hrep y, hv0, zero_dotProduct, LinearMap.zero_apply])

private lemma affineLPV_isObservable_iff_forall_mulVec_eq_zero {P Ψ X U Y : Type*}
    [Fintype X] [DecidableEq X] (sys : AffineLPV P Ψ X U Y ℝ) :
    sys.IsObservable ↔ ∀ x : X → ℝ,
      (∀ (w : List (Option Ψ)) (i : Option Ψ), (sys.C i * wordMat sys.A w) *ᵥ x = 0) → x = 0 := by
  rw [sys.isObservable_iff, eq_bot_iff]; constructor
  · intro h x hx; exact (Submodule.mem_bot ℝ).mp (h ((sys.mem_unobsSubmodule_iff x).mpr hx))
  · intro h x hx; exact (Submodule.mem_bot ℝ).mpr (h x ((sys.mem_unobsSubmodule_iff x).mp hx))

/-- Reachability equivalence between `sys` and `falpvToLFT sys M_psi`. -/
theorem falpvToLFT_isReachable_iff {ι Ψ U Y : Type*} {S : ι → Type*} {X : Type u}
    {S_bar : ι → Type u} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype Ψ] [Fintype X] [DecidableEq X] [∀ i, Fintype (S_bar i)]
    [∀ i, DecidableEq (S_bar i)] [Fintype U] [Finite Y] {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M)
    (sys : AffineLPV (UnitHyperCube ι) Ψ X U Y ℝ) (hbasis : sys.basis = fun l p ↦ ψ p l)
    (hli : LinearIndependent ℝ sys.augBasis) {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
    (hmin_psi : M_psi.IsMinimal) (hS_psi : M_psi.IsStable)
    (hIO_psi : M_psi.formalIO = tildeS_Sigma M sys) :
    sys.IsReachable ↔ (falpvToLFT sys M_psi).IsReachable := by
  classical
  have hli_psi : LinearIndependent ℝ (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l)) := by
    have haug : sys.augBasis = Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l) := by
      rw [sys.augBasis_def, hbasis]
    rwa [← haug]
  constructor
  · intro hR
    rw [affineLPV_isReachable_iff_forall_vecMul_eq_zero] at hR
    rw [DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero]
    have hnone : ∀ v : X → ℝ,
        (∀ w : List (Option ι), v ᵥ* (falpvToLFT sys M_psi).reachWord w none = 0) → v = 0 := by
      intro v hv; refine hR v fun w' j' ↦ ?_
      obtain ⟨S_K, α_K, hlim⟩ := falpvToLFT_lemma5_reach ψ hli_psi w' j'
      have hlim_v := ((Continuous.matrix_vecMul (continuous_const (y := v))
        continuous_id).tendsto (wordMat sys.A w' * sys.B j')).comp (hlim hM hbasis hS_psi hIO_psi)
      have hzero : Filter.Tendsto
          (fun K ↦ v ᵥ* ∑ w ∈ S_K K, α_K K w • (falpvToLFT sys M_psi).reachWord w none)
          Filter.atTop (nhds (0 : U → ℝ)) := tendsto_const_nhds.congr fun K ↦ by
        rw [Matrix.vecMul_sum]
        exact (Finset.sum_eq_zero fun w _ ↦ by rw [Matrix.vecMul_smul, hv w, smul_zero]).symm
      exact tendsto_nhds_unique hlim_v hzero
    intro k v hv; cases k with
    | none => exact hnone v hv
    | some j =>
      have hR_psi : M_psi.IsReachable :=
        ((DiscreteLFT.isMinimal_iff_isReachable_and_isObservable M_psi).mp hmin_psi).1
      rw [DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero] at hR_psi
      refine hR_psi j v fun w_m ↦ ?_; ext col; cases col with
      | inr u =>
        have hcol : (v ᵥ* M_psi.reachWord w_m j) (Sum.inr u) =
            (v ᵥ* (falpvToLFT sys M_psi).reachWord (w_m.map some) (some j)) u := by
          simp only [Matrix.vecMul, dotProduct, discreteLFT_reachWord_apply_inr,
            falpvToLFT_reachWord_map_some_some]
        rw [hcol, hv (w_m.map some), Pi.zero_apply, Pi.zero_apply]
      | inl x =>
        let R_inl : Matrix (S_bar j) X ℝ :=
          Matrix.of fun a x' ↦ M_psi.reachWord w_m j a (Sum.inl x')
        have hv' : v ᵥ* R_inl = 0 := hnone (v ᵥ* R_inl) fun w₁ ↦ by
          rw [Matrix.vecMul_vecMul]
          have hR_eq : R_inl * (falpvToLFT sys M_psi).reachWord w₁ none =
              (falpvToLFT sys M_psi).reachWord (w₁ ++ none :: w_m.map some) (some j) := by
            dsimp only [R_inl]
            rw [discreteLFT_reachWord_inl_eq, falpvToLFT_reachWord_append_none_map_some_some]
          rw [hR_eq, hv]
        simpa [R_inl, Matrix.vecMul, dotProduct] using congrFun hv' x
  · intro hR_lft
    rw [DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero] at hR_lft
    rw [affineLPV_isReachable_iff_forall_vecMul_eq_zero]
    intro v hv; refine hR_lft none v fun w ↦ ?_
    obtain ⟨words, c, hc⟩ := falpvToLFT_lemma3_reachWord M w
    rw [hc hIO_psi, Matrix.vecMul_sum]
    refine Finset.sum_eq_zero fun w' _ ↦ ?_; rw [Matrix.vecMul_sum]
    refine Finset.sum_eq_zero fun j' _ ↦ ?_; rw [Matrix.vecMul_smul, hv w' j', smul_zero]

/-- Observability equivalence between `sys` and `falpvToLFT sys M_psi`. -/
theorem falpvToLFT_isObservable_iff {ι Ψ U Y : Type*} {S : ι → Type*} {X : Type u}
    {S_bar : ι → Type u} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype Ψ] [Fintype X] [DecidableEq X] [∀ i, Fintype (S_bar i)]
    [∀ i, DecidableEq (S_bar i)] [Finite U] [Finite Y] {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M)
    (sys : AffineLPV (UnitHyperCube ι) Ψ X U Y ℝ) (hbasis : sys.basis = fun l p ↦ ψ p l)
    (hli : LinearIndependent ℝ sys.augBasis) {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
    (hmin_psi : M_psi.IsMinimal) (hS_psi : M_psi.IsStable)
    (hIO_psi : M_psi.formalIO = tildeS_Sigma M sys) :
    sys.IsObservable ↔ (falpvToLFT sys M_psi).IsObservable := by
  classical
  have hli_psi : LinearIndependent ℝ (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l)) := by
    have haug : sys.augBasis = Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l) := by
      rw [sys.augBasis_def, hbasis]
    rwa [← haug]
  constructor
  · intro hO
    rw [affineLPV_isObservable_iff_forall_mulVec_eq_zero] at hO
    rw [DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero]
    have hnone : ∀ x : X → ℝ,
        (∀ w : List (Option ι), (falpvToLFT sys M_psi).obsWord none w *ᵥ x = 0) → x = 0 := by
      intro x hx; refine hO x fun v' i' ↦ ?_
      obtain ⟨S_K, α_K, hlim⟩ := falpvToLFT_lemma5_obs ψ hli_psi i' v'
      have hlim_x := ((Continuous.matrix_mulVec continuous_id
        (continuous_const (y := x))).tendsto (sys.C i' * wordMat sys.A v')).comp
        (hlim hM hbasis hS_psi hIO_psi)
      have hzero : Filter.Tendsto
          (fun K ↦ (∑ w ∈ S_K K, α_K K w • (falpvToLFT sys M_psi).obsWord none w) *ᵥ x)
          Filter.atTop (nhds (0 : Y → ℝ)) := tendsto_const_nhds.congr fun K ↦ by
        rw [Matrix.sum_mulVec]
        exact (Finset.sum_eq_zero fun w _ ↦ by rw [Matrix.smul_mulVec, hx w, smul_zero]).symm
      exact tendsto_nhds_unique hlim_x hzero
    intro k x hx; cases k with
    | none => exact hnone x hx
    | some i =>
      have _ := Fintype.ofFinite U
      have hO_psi : M_psi.IsObservable :=
        ((DiscreteLFT.isMinimal_iff_isReachable_and_isObservable M_psi).mp hmin_psi).2
      rw [DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero] at hO_psi
      refine hO_psi i x fun w_m ↦ ?_; ext row; cases row with
      | inr y =>
        have hrow : (M_psi.obsWord i w_m *ᵥ x) (Sum.inr y) =
            ((falpvToLFT sys M_psi).obsWord (some i) (w_m.map some) *ᵥ x) y := by
          simp only [Matrix.mulVec, dotProduct, discreteLFT_obsWord_apply_inr,
            falpvToLFT_obsWord_some_map_some]
        rw [hrow, hx (w_m.map some), Pi.zero_apply, Pi.zero_apply]
      | inl x' =>
        let O_inl : Matrix X (S_bar i) ℝ :=
          Matrix.of fun a b ↦ M_psi.obsWord i w_m (Sum.inl a) b
        have hx' : O_inl *ᵥ x = 0 := hnone (O_inl *ᵥ x) fun w₂ ↦ by
          rw [Matrix.mulVec_mulVec]
          have hO_eq : (falpvToLFT sys M_psi).obsWord none w₂ * O_inl =
              (falpvToLFT sys M_psi).obsWord (some i) (w_m.map some ++ none :: w₂) := by
            dsimp only [O_inl]
            rw [discreteLFT_obsWord_inl_eq, falpvToLFT_obsWord_some_map_some_append_none]
          rw [hO_eq, hx]
        simpa [O_inl, Matrix.mulVec, dotProduct] using congrFun hx' x'
  · intro hO_lft
    rw [DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero] at hO_lft
    rw [affineLPV_isObservable_iff_forall_mulVec_eq_zero]
    intro x hx; refine hO_lft none x fun w ↦ ?_
    obtain ⟨words, c, hc⟩ := falpvToLFT_lemma3_obsWord M w
    rw [hc hIO_psi, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun w' _ ↦ ?_; rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i' _ ↦ ?_; rw [Matrix.smul_mulVec, hx w' i', smul_zero]

/-- Minimality equivalence `th:FALPVtoLFT:part2`:
`sys.IsMinimal ↔ (falpvToLFT sys M_psi).IsMinimal`. -/
theorem falpvToLFT_part2 {ι Ψ U Y : Type*} {S : ι → Type*} {X : Type u}
    {S_bar : ι → Type u} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype Ψ] [Fintype X] [DecidableEq X] [∀ i, Fintype (S_bar i)]
    [∀ i, DecidableEq (S_bar i)] [Fintype U] [Finite Y] {ψ : UnitHyperCube ι → Ψ → ℝ}
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M)
    (sys : AffineLPV (UnitHyperCube ι) Ψ X U Y ℝ) (hbasis : sys.basis = fun l p ↦ ψ p l)
    (hli : LinearIndependent ℝ sys.augBasis) {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
    (hmin_psi : M_psi.IsMinimal) (hS_psi : M_psi.IsStable)
    (hIO_psi : M_psi.formalIO = tildeS_Sigma M sys) :
    sys.IsMinimal ↔ (falpvToLFT sys M_psi).IsMinimal := by
  rw [sys.isMinimal_iff_isReachable_and_isObservable hli,
    DiscreteLFT.isMinimal_iff_isReachable_and_isObservable,
    falpvToLFT_isReachable_iff hM sys hbasis hli hmin_psi hS_psi hIO_psi,
    falpvToLFT_isObservable_iff hM sys hbasis hli hmin_psi hS_psi hIO_psi]

/-- Isomorphism equivalence between minimal AF-LPV models and their minimal associated LFTs
when `M₁.formalIO = M₂.formalIO`. -/
theorem falpvToLFT_isIso_iff {ι Ψ U Y : Type*} {S₁ S₂ : ι → Type v} {X₁ : Type u}
    {S_bar₁ : ι → Type u} {X₂ : Type u} {S_bar₂ : ι → Type u} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)] [∀ i, Fintype (S₂ i)]
    [∀ i, DecidableEq (S₂ i)] [Fintype Ψ] [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] [∀ i, Fintype (S_bar₁ i)] [∀ i, DecidableEq (S_bar₁ i)]
    [∀ i, Fintype (S_bar₂ i)] [∀ i, DecidableEq (S_bar₂ i)] [Fintype U] [Finite Y]
    (ψ : UnitHyperCube ι → Ψ → ℝ) (sys₁ : AffineLPV (UnitHyperCube ι) Ψ X₁ U Y ℝ)
    (sys₂ : AffineLPV (UnitHyperCube ι) Ψ X₂ U Y ℝ) (hbasis₁ : sys₁.basis = fun l p ↦ ψ p l)
    (hbasis₂ : sys₂.basis = fun l p ↦ ψ p l) (hli : LinearIndependent ℝ sys₁.augBasis)
    (hmin₁ : sys₁.IsMinimal) (hmin₂ : sys₂.IsMinimal)
    {M₁ : DiscreteLFT ι S₁ (Fin 1) Ψ ℝ} {M₂ : DiscreteLFT ι S₂ (Fin 1) Ψ ℝ}
    (hM₁ : IsPsiRealization ψ M₁) (hM₂ : IsPsiRealization ψ M₂)
    (hM_eq : M₁.formalIO = M₂.formalIO) {M_psi₁ : DiscreteLFT ι S_bar₁ (X₁ ⊕ U) (X₁ ⊕ Y) ℝ}
    {M_psi₂ : DiscreteLFT ι S_bar₂ (X₂ ⊕ U) (X₂ ⊕ Y) ℝ} (hmin_psi₁ : M_psi₁.IsMinimal)
    (hmin_psi₂ : M_psi₂.IsMinimal) (hS₁ : M_psi₁.IsStable) (hS₂ : M_psi₂.IsStable)
    (hIO₁ : M_psi₁.formalIO = tildeS_Sigma M₁ sys₁)
    (hIO₂ : M_psi₂.formalIO = tildeS_Sigma M₂ sys₂) :
    sys₁.IsIso sys₂ ↔ (falpvToLFT sys₁ M_psi₁).IsIso (falpvToLFT sys₂ M_psi₂) := by
  have hli₂ : LinearIndependent ℝ sys₂.augBasis := by
    have haug : sys₁.augBasis = sys₂.augBasis := by
      rw [sys₁.augBasis_def, sys₂.augBasis_def, hbasis₁, hbasis₂]
    rwa [← haug]
  constructor
  · intro hiso
    have hfio := falpvToLFT_part1_forward ψ sys₁ sys₂ hbasis₁ hbasis₂ hli hM_eq hIO₁ hIO₂
      hiso.isIOEquivalent
    have hml₁ := (falpvToLFT_part2 hM₁ sys₁ hbasis₁ hli hmin_psi₁ hS₁ hIO₁).mp hmin₁
    have hml₂ := (falpvToLFT_part2 hM₂ sys₂ hbasis₂ hli₂ hmin_psi₂ hS₂ hIO₂).mp hmin₂
    exact DiscreteLFT.isIso_of_isMinimal_of_formalIO_eq hml₁ hml₂ hfio
  · intro hiso_lft
    have hio := falpvToLFT_part1_backward ψ sys₁ sys₂ hbasis₁ hbasis₂ hli hM₁ hM₂ hS₁ hS₂ hIO₁
      hIO₂ hiso_lft.formalIO_eq
    exact sys₁.isIso_of_isMinimal_of_isIOEquivalent sys₂ (hbasis₁.trans hbasis₂.symm)
      hli hmin₁ hmin₂ hio

end Part2

/-! ### 4. Structural minimality and structural identifiability (`rem:related`) -/

section StructuralProperties

/-- A family of AF-LPV models `L : ∀ θ, AffineLPV P Ψ (X θ) U Y ℝ` is structurally minimal if
every specialization `L θ` is minimal. -/
def IsStructurallyMinimalFALPV {Θ P Ψ U Y : Type*} {X : Θ → Type u} [Fintype Ψ] [Fintype U]
    [∀ θ, Fintype (X θ)] (L : ∀ θ, AffineLPV P Ψ (X θ) U Y ℝ) : Prop :=
  ∀ θ, (L θ).IsMinimal

theorem isStructurallyMinimalFALPV_def {Θ P Ψ U Y : Type*} {X : Θ → Type u} [Fintype Ψ]
    [Fintype U] [∀ θ, Fintype (X θ)] (L : ∀ θ, AffineLPV P Ψ (X θ) U Y ℝ) :
    IsStructurallyMinimalFALPV L = ∀ θ, (L θ).IsMinimal := by rfl

@[simp] lemma isStructurallyMinimalFALPV_iff_forall {Θ P Ψ U Y : Type*} {X : Θ → Type u}
    [Fintype Ψ] [Fintype U] [∀ θ, Fintype (X θ)] (L : ∀ θ, AffineLPV P Ψ (X θ) U Y ℝ) :
    IsStructurallyMinimalFALPV L ↔ ∀ θ, (L θ).IsMinimal := by exact Iff.rfl

/-- A family of AF-LPV models `L : ∀ θ, AffineLPV P Ψ (X θ) U Y ℝ` is structurally identifiable
if distinct parameters yield non-input-output-equivalent models. -/
def IsStructurallyIdentifiableFALPV {Θ P Ψ U Y : Type*} {X : Θ → Type u} [Fintype Ψ] [Fintype U]
    [∀ θ, Fintype (X θ)] (L : ∀ θ, AffineLPV P Ψ (X θ) U Y ℝ) : Prop :=
  ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ¬ (L θ₁).IsIOEquivalent (L θ₂)

theorem isStructurallyIdentifiableFALPV_def {Θ P Ψ U Y : Type*} {X : Θ → Type u} [Fintype Ψ]
    [Fintype U] [∀ θ, Fintype (X θ)] (L : ∀ θ, AffineLPV P Ψ (X θ) U Y ℝ) :
    IsStructurallyIdentifiableFALPV L =
      ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ¬ (L θ₁).IsIOEquivalent (L θ₂) := by rfl

@[simp] lemma isStructurallyIdentifiableFALPV_iff_forall {Θ P Ψ U Y : Type*} {X : Θ → Type u}
    [Fintype Ψ] [Fintype U] [∀ θ, Fintype (X θ)] (L : ∀ θ, AffineLPV P Ψ (X θ) U Y ℝ) :
    IsStructurallyIdentifiableFALPV L ↔
      ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ¬ (L θ₁).IsIOEquivalent (L θ₂) := by exact Iff.rfl

/-- A family of discrete LFT models `M_p : ∀ θ, DiscreteLFT ι (S θ) U Y ℝ` is structurally minimal
if every specialization `M_p θ` is minimal. -/
def IsStructurallyMinimalLFT {Θ ι U Y : Type*} {S : Θ → ι → Type u} [Fintype ι] [DecidableEq ι]
    [∀ θ i, Fintype (S θ i)] [∀ θ i, DecidableEq (S θ i)]
    (M_p : ∀ θ, DiscreteLFT ι (S θ) U Y ℝ) : Prop :=
  ∀ θ, (M_p θ).IsMinimal

theorem isStructurallyMinimalLFT_def {Θ ι U Y : Type*} {S : Θ → ι → Type u} [Fintype ι]
    [DecidableEq ι] [∀ θ i, Fintype (S θ i)] [∀ θ i, DecidableEq (S θ i)]
    (M_p : ∀ θ, DiscreteLFT ι (S θ) U Y ℝ) :
    IsStructurallyMinimalLFT M_p = ∀ θ, (M_p θ).IsMinimal := by rfl

@[simp] lemma isStructurallyMinimalLFT_iff {Θ ι U Y : Type*} {S : Θ → ι → Type u} [Fintype ι]
    [DecidableEq ι] [∀ θ i, Fintype (S θ i)] [∀ θ i, DecidableEq (S θ i)]
    (M_p : ∀ θ, DiscreteLFT ι (S θ) U Y ℝ) :
    IsStructurallyMinimalLFT M_p ↔ ∀ θ, (M_p θ).IsMinimal := by exact Iff.rfl

/-- A family of discrete LFT models `M_p : ∀ θ, DiscreteLFT ι (S θ) U Y ℝ` is structurally
identifiable if distinct parameters yield distinct formal input-output maps. -/
def IsStructurallyIdentifiableLFT {Θ ι U Y : Type*} {S : Θ → ι → Type u} [Fintype ι]
    [DecidableEq ι] [∀ θ i, Fintype (S θ i)] [∀ θ i, DecidableEq (S θ i)]
    (M_p : ∀ θ, DiscreteLFT ι (S θ) U Y ℝ) : Prop :=
  ∀ θ₁ θ₂, θ₁ ≠ θ₂ → (M_p θ₁).formalIO ≠ (M_p θ₂).formalIO

theorem isStructurallyIdentifiableLFT_def {Θ ι U Y : Type*} {S : Θ → ι → Type u} [Fintype ι]
    [DecidableEq ι] [∀ θ i, Fintype (S θ i)] [∀ θ i, DecidableEq (S θ i)]
    (M_p : ∀ θ, DiscreteLFT ι (S θ) U Y ℝ) :
    IsStructurallyIdentifiableLFT M_p =
      ∀ θ₁ θ₂, θ₁ ≠ θ₂ → (M_p θ₁).formalIO ≠ (M_p θ₂).formalIO := by rfl

@[simp] lemma isStructurallyIdentifiableLFT_iff {Θ ι U Y : Type*} {S : Θ → ι → Type u}
    [Fintype ι] [DecidableEq ι] [∀ θ i, Fintype (S θ i)] [∀ θ i, DecidableEq (S θ i)]
    (M_p : ∀ θ, DiscreteLFT ι (S θ) U Y ℝ) :
    IsStructurallyIdentifiableLFT M_p ↔
      ∀ θ₁ θ₂, θ₁ ≠ θ₂ → (M_p θ₁).formalIO ≠ (M_p θ₂).formalIO := by exact Iff.rfl

/-- An AF-LPV parametrization `L` is structurally minimal iff the associated LFT parametrization
`M_p` originating from `L` is structurally minimal. -/
theorem isStructurallyMinimalFALPV_iff {Θ ι Ψ U Y : Type*} {S : ι → Type*} {X : Θ → Type u}
    {S_bar : Θ → ι → Type u} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] [Fintype Ψ] [∀ θ, Fintype (X θ)] [∀ θ, DecidableEq (X θ)]
    [∀ θ i, Fintype (S_bar θ i)] [∀ θ i, DecidableEq (S_bar θ i)] [Fintype U] [Finite Y]
    (ψ : UnitHyperCube ι → Ψ → ℝ) {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M)
    (hli_psi : LinearIndependent ℝ (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l)))
    (L : ∀ θ, AffineLPV (UnitHyperCube ι) Ψ (X θ) U Y ℝ)
    (hbasis : ∀ θ, (L θ).basis = fun l p ↦ ψ p l)
    (M_psi : ∀ θ, DiscreteLFT ι (S_bar θ) (X θ ⊕ U) (X θ ⊕ Y) ℝ)
    (hmin_psi : ∀ θ, (M_psi θ).IsMinimal) (hS_psi : ∀ θ, (M_psi θ).IsStable)
    (hIO_psi : ∀ θ, (M_psi θ).formalIO = tildeS_Sigma M (L θ))
    (M_p : ∀ θ, DiscreteLFT (Option ι) (falpvStateFam (X θ) (S_bar θ)) U Y ℝ)
    (hMp : ∀ θ, M_p θ = falpvToLFT (L θ) (M_psi θ)) :
    IsStructurallyMinimalFALPV L ↔ IsStructurallyMinimalLFT M_p := by
  rw [isStructurallyMinimalFALPV_iff_forall, isStructurallyMinimalLFT_iff]
  refine forall_congr' fun θ ↦ ?_
  have hli_θ : LinearIndependent ℝ (L θ).augBasis := by
    rw [(L θ).augBasis_def, hbasis θ]; exact hli_psi
  rw [hMp θ]
  exact falpvToLFT_part2 hM (L θ) (hbasis θ) hli_θ (hmin_psi θ) (hS_psi θ) (hIO_psi θ)

/-- An AF-LPV parametrization `L` is structurally identifiable iff the associated LFT
parametrization `M_p` originating from `L` is structurally identifiable. -/
theorem isStructurallyIdentifiableFALPV_iff {Θ ι Ψ U Y : Type*} {S : ι → Type*} {X : Θ → Type u}
    {S_bar : Θ → ι → Type u} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] [Fintype Ψ] [∀ θ, Fintype (X θ)] [∀ θ, DecidableEq (X θ)]
    [∀ θ i, Fintype (S_bar θ i)] [∀ θ i, DecidableEq (S_bar θ i)] [Fintype U] [Finite Y]
    (ψ : UnitHyperCube ι → Ψ → ℝ) {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M)
    (hli_psi : LinearIndependent ℝ (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l)))
    (L : ∀ θ, AffineLPV (UnitHyperCube ι) Ψ (X θ) U Y ℝ)
    (hbasis : ∀ θ, (L θ).basis = fun l p ↦ ψ p l)
    (M_psi : ∀ θ, DiscreteLFT ι (S_bar θ) (X θ ⊕ U) (X θ ⊕ Y) ℝ)
    (hS_psi : ∀ θ, (M_psi θ).IsStable) (hIO_psi : ∀ θ, (M_psi θ).formalIO = tildeS_Sigma M (L θ))
    (M_p : ∀ θ, DiscreteLFT (Option ι) (falpvStateFam (X θ) (S_bar θ)) U Y ℝ)
    (hMp : ∀ θ, M_p θ = falpvToLFT (L θ) (M_psi θ)) :
    IsStructurallyIdentifiableFALPV L ↔ IsStructurallyIdentifiableLFT M_p := by
  rw [isStructurallyIdentifiableFALPV_iff_forall, isStructurallyIdentifiableLFT_iff]
  refine forall_congr' fun θ₁ ↦ forall_congr' fun θ₂ ↦ imp_congr_right fun _ ↦ ?_
  have hli_θ₁ : LinearIndependent ℝ (L θ₁).augBasis := by
    rw [(L θ₁).augBasis_def, hbasis θ₁]; exact hli_psi
  rw [hMp θ₁, hMp θ₂]
  exact not_congr (falpvToLFT_part1 ψ hM (L θ₁) (L θ₂) (hbasis θ₁) (hbasis θ₂) hli_θ₁
    (hS_psi θ₁) (hS_psi θ₂) (hIO_psi θ₁) (hIO_psi θ₂))

/-- A structurally minimal AF-LPV parametrization with shared linearly independent augmented basis
is structurally identifiable iff no two distinct parameter values yield isomorphic realizations. -/
theorem isStructurallyIdentifiableFALPV_iff_no_distinct_isIso {Θ P Ψ U Y : Type*}
    {X : Θ → Type u} [Fintype Ψ] [Fintype U] [∀ θ, Fintype (X θ)] [∀ θ, DecidableEq (X θ)]
    (L : ∀ θ, AffineLPV P Ψ (X θ) U Y ℝ) (hmin : IsStructurallyMinimalFALPV L)
    (hbasis : ∀ θ₁ θ₂, (L θ₁).basis = (L θ₂).basis)
    (hli : ∀ θ, LinearIndependent ℝ (L θ).augBasis) :
    IsStructurallyIdentifiableFALPV L ↔ ∀ θ₁ θ₂, (L θ₁).IsIso (L θ₂) → θ₁ = θ₂ := by
  rw [isStructurallyIdentifiableFALPV_iff_forall]; constructor
  · intro hid θ₁ θ₂ hiso; by_contra hne; exact hid θ₁ θ₂ hne hiso.isIOEquivalent
  · intro hno θ₁ θ₂ hne hio
    exact hne (hno θ₁ θ₂ ((L θ₁).isIso_of_isMinimal_of_isIOEquivalent (L θ₂) (hbasis θ₁ θ₂)
      (hli θ₁) ((isStructurallyMinimalFALPV_iff_forall L).mp hmin θ₁)
      ((isStructurallyMinimalFALPV_iff_forall L).mp hmin θ₂) hio))

end StructuralProperties

/-! ### 5. Joint non-vacuity witness for Theorem 1 -/

section JointNonVacuity

private def witnessPsi (p : UnitHyperCube (Fin 1)) (_ : Fin 1) : ℝ := p.1 0

private def witnessM : DiscreteLFT (Fin 1) (fun _ ↦ Fin 1) (Fin 1) (Fin 1) ℝ where
  A := 0; B := Matrix.of fun _ _ ↦ 1; C := Matrix.of fun _ _ ↦ 1; D := 0

private def witnessSys : AffineLPV (UnitHyperCube (Fin 1)) (Fin 1) (Fin 2) (Fin 1) (Fin 1) ℝ where
  basis := fun l p ↦ witnessPsi p l
  A := fun k ↦ match k with | none => !![0, 1; 0, 0] | some _ => !![0, 0; 1, 0]
  B := fun k ↦ match k with | none => !![1; 0] | some _ => 0
  C := fun k ↦ match k with | none => !![0, 1] | some _ => 0
  D := fun _ ↦ 0

private def witnessMPsi :
    DiscreteLFT (Fin 1) (fun _ ↦ Fin 1) (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ where
  A := 0
  B := Matrix.of fun _ col ↦ if col = Sum.inl 0 then 1 else 0
  C := Matrix.of fun row _ ↦ if row = Sum.inl 1 then 1 else 0
  D := 0

private lemma witnessM_isPsiRealization : IsPsiRealization witnessPsi witnessM := by
  rw [isPsiRealization_iff]; refine ⟨?_, ?_, rfl, fun p ↦ ?_⟩
  · rw [DiscreteLFT.isMinimal_iff_isReachable_and_isObservable]
    refine ⟨(DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero _).mpr fun j v hv ↦ ?_,
      (DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero _).mpr fun i x hx ↦ ?_⟩
    · have hj : j = 0 := Subsingleton.elim j 0; subst hj
      have h0 := congrFun (hv []) 0; rw [DiscreteLFT.reachWord_nil] at h0
      ext a; have ha : a = 0 := Subsingleton.elim a 0; subst ha
      simpa [Matrix.vecMul, dotProduct, DiscreteLFT.blockB_apply, witnessM] using h0
    · have hi : i = 0 := Subsingleton.elim i 0; subst hi
      have h0 := congrFun (hx []) 0; rw [DiscreteLFT.obsWord_nil] at h0
      ext a; have ha : a = 0 := Subsingleton.elim a 0; subst ha
      simpa [Matrix.mulVec, dotProduct, DiscreteLFT.blockC_apply, witnessM] using h0
  · rw [DiscreteLFT.isStable_iff]; refine ⟨fun _ ↦ 1, fun _ ↦ Matrix.PosDef.one, ?_⟩
    have hA : witnessM.A = 0 := rfl; rw [hA, Matrix.mul_zero, sub_zero]
    change (Matrix.blockDiagonal' (1 : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ)).PosDef
    rw [Matrix.blockDiagonal'_one]; exact Matrix.PosDef.one
  · ext l; rw [DiscreteLFT.evalConst_def]
    have hD : witnessM.D = 0 := rfl; have hA : witnessM.A = 0 := rfl
    rw [hD, hA, zero_add, Matrix.zero_mul, sub_zero, inv_one, Matrix.mul_one]
    simp [Matrix.mul_apply, Fintype.sum_sigma, witnessM, deltaConst_apply_eq, witnessPsi]

private lemma witnessSys_linearIndependent : LinearIndependent ℝ witnessSys.augBasis := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let p₀ : UnitHyperCube (Fin 1) := ⟨fun _ ↦ 0, fun _ ↦ by simp⟩
  let p₁ : UnitHyperCube (Fin 1) := ⟨fun _ ↦ 1, fun _ ↦ by simp⟩
  have h0 := congrFun hc p₀; have h1 := congrFun hc p₁
  simp only [Fintype.sum_option, Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply,
    AffineLPV.augBasis_none, AffineLPV.augBasis_some, smul_eq_mul, mul_one,
    Pi.zero_apply, witnessSys, witnessPsi, p₀, p₁, mul_zero, add_zero] at h0 h1
  intro k; cases k with | none => exact h0 | some i =>
    have hi : i = 0 := Subsingleton.elim i 0; subst hi; linarith

private lemma witnessSys_isMinimal : witnessSys.IsMinimal := by
  rw [witnessSys.isMinimal_iff_isReachable_and_isObservable witnessSys_linearIndependent]
  refine ⟨(affineLPV_isReachable_iff_forall_vecMul_eq_zero witnessSys).mpr fun v hv ↦ ?_,
    (affineLPV_isObservable_iff_forall_mulVec_eq_zero witnessSys).mpr fun x hx ↦ ?_⟩
  · have h0 := congrFun (hv [] none) 0; have h1 := congrFun (hv [some 0] none) 0
    simp only [wordMat_nil, wordMat_cons, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.one_apply, witnessSys, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_one, mul_zero, one_mul,
      add_zero, zero_add, Pi.zero_apply] at h0 h1
    ext i; fin_cases i
    · exact h0
    · exact h1
  · have h0 := congrFun (hx [] none) 0; have h1 := congrFun (hx [some 0] none) 0
    simp only [wordMat_nil, wordMat_cons, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.one_apply, witnessSys, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, one_mul, add_zero,
      zero_add, Pi.zero_apply] at h0 h1
    ext i; fin_cases i
    · exact h1
    · exact h0

private lemma witnessMPsi_props :
    witnessMPsi.IsMinimal ∧ witnessMPsi.IsStable ∧
      witnessMPsi.formalIO = tildeS_Sigma witnessM witnessSys := by
  refine ⟨?_, ?_, ?_⟩
  · rw [DiscreteLFT.isMinimal_iff_isReachable_and_isObservable]
    refine ⟨(DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero _).mpr fun j v hv ↦ ?_,
      (DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero _).mpr fun i x hx ↦ ?_⟩
    · have hj : j = 0 := Subsingleton.elim j 0; subst hj
      have h0 := congrFun (hv []) (Sum.inl 0); rw [DiscreteLFT.reachWord_nil] at h0
      ext a; have ha : a = 0 := Subsingleton.elim a 0; subst ha
      simpa [Matrix.vecMul, dotProduct, DiscreteLFT.blockB_apply, witnessMPsi] using h0
    · have hi : i = 0 := Subsingleton.elim i 0; subst hi
      have h0 := congrFun (hx []) (Sum.inl 1); rw [DiscreteLFT.obsWord_nil] at h0
      ext a; have ha : a = 0 := Subsingleton.elim a 0; subst ha
      simpa [Matrix.mulVec, dotProduct, DiscreteLFT.blockC_apply, witnessMPsi] using h0
  · rw [DiscreteLFT.isStable_iff]; refine ⟨fun _ ↦ 1, fun _ ↦ Matrix.PosDef.one, ?_⟩
    have hA : witnessMPsi.A = 0 := rfl; rw [hA, Matrix.mul_zero, sub_zero]
    change (Matrix.blockDiagonal' (1 : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ)).PosDef
    rw [Matrix.blockDiagonal'_one]; exact Matrix.PosDef.one
  · funext ν; cases ν with
    | nil =>
      rw [DiscreteLFT.formalIO_nil, tildeS_Sigma_nil witnessM_isPsiRealization.D_eq_zero]; rfl
    | cons a rest => cases rest with
      | nil =>
        have ha : a = 0 := Subsingleton.elim a 0; subst ha
        rw [DiscreteLFT.formalIO_singleton, tildeS_Sigma_def, Fin.sum_univ_one]
        have hM1 : witnessM.formalIO [0] 0 0 = 1 := by
          rw [DiscreteLFT.formalIO_singleton, Matrix.mul_apply, Fintype.sum_unique]
          simp [DiscreteLFT.blockC_apply, DiscreteLFT.blockB_apply, witnessM]
        rw [hM1, one_smul]; ext row col
        simp only [Matrix.mul_apply, Fintype.sum_unique, DiscreteLFT.blockC_apply,
          DiscreteLFT.blockB_apply, witnessMPsi, Matrix.of_apply]
        rcases row with r | r <;> rcases col with c | c <;>
          fin_cases r <;> fin_cases c <;> simp [witnessSys]
      | cons b rest' =>
        have hwa1 : witnessMPsi.wordAFull (a :: b :: rest') = 0 := by
          rw [DiscreteLFT.wordAFull_cons_cons]
          have hA : witnessMPsi.A = 0 := rfl; rw [hA, Matrix.mul_zero, Matrix.zero_mul]
        have hwa2 : witnessM.wordAFull (a :: b :: rest') = 0 := by
          rw [DiscreteLFT.wordAFull_cons_cons]
          have hA : witnessM.A = 0 := rfl; rw [hA, Matrix.mul_zero, Matrix.zero_mul]
        rw [DiscreteLFT.formalIO_def]; dsimp only
        rw [hwa1, Matrix.mul_zero, Matrix.zero_mul, tildeS_Sigma_def, Fin.sum_univ_one]
        rw [DiscreteLFT.formalIO_def]; dsimp only
        rw [hwa2, Matrix.mul_zero, Matrix.zero_mul]; simp

/-- Joint non-vacuity witness showing all hypotheses of `falpvToLFT_part0_unique_sol`,
`falpvToLFT_part1`, and `falpvToLFT_part2` hold simultaneously on a concrete non-degenerate
2-state AF-LPV realization over `UnitHyperCube (Fin 1)`. -/
theorem joint_nonvacuity_th_FALPVtoLFT :
    ∃ (ψ : UnitHyperCube (Fin 1) → Fin 1 → ℝ)
      (M : DiscreteLFT (Fin 1) (fun _ ↦ Fin 1) (Fin 1) (Fin 1) ℝ)
      (sys : AffineLPV (UnitHyperCube (Fin 1)) (Fin 1) (Fin 2) (Fin 1) (Fin 1) ℝ)
      (M_psi : DiscreteLFT (Fin 1) (fun _ ↦ Fin 1) (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ),
      IsPsiRealization ψ M ∧ sys.basis = (fun l p ↦ ψ p l) ∧
        LinearIndependent ℝ sys.augBasis ∧ sys.IsMinimal ∧ M_psi.IsMinimal ∧
        M_psi.IsStable ∧ M_psi.formalIO = tildeS_Sigma M sys ∧
        sys.dim = 2 ∧ sys.A (some 0) ≠ 0 ∧ (falpvToLFT sys M_psi).IsMinimal ∧
        (falpvToLFT sys M_psi).dim = 3 := by
  refine ⟨witnessPsi, witnessM, witnessSys, witnessMPsi, witnessM_isPsiRealization, rfl,
    witnessSys_linearIndependent, witnessSys_isMinimal, witnessMPsi_props.1,
    witnessMPsi_props.2.1, witnessMPsi_props.2.2, ?_, ?_, ?_, ?_⟩
  · rw [AffineLPV.dim_def, Fintype.card_fin]
  · intro h0; have h10 := congrFun (congrFun h0 1) 0; simp [witnessSys] at h10
  · exact (falpvToLFT_part2 witnessM_isPsiRealization witnessSys rfl
      witnessSys_linearIndependent witnessMPsi_props.1 witnessMPsi_props.2.1
      witnessMPsi_props.2.2).mp witnessSys_isMinimal
  · rw [falpvToLFT_dim, AffineLPV.dim_def, DiscreteLFT.dim_def]; simp

end JointNonVacuity

end Papers.arxiv_2505_14993
