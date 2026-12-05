module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08924.SuperOperators

/-!
# Faithful Positive Cones, Strict Positivity, and Projective State Action

Formalizes the positive faithful cone $\mathcal{P}(\mathbb{M}_D)$ of super-operators with
$\ker(\varphi) \cap \mathbb{S}_D = \emptyset$, strict positivity (positivity-improving maps),
adjoint and composition closure, Borel measurability of both cones, and the projective state action
$\varphi \cdot \rho = \varphi(\rho) / \mathrm{Tr}(\varphi(\rho))$ with its composition law,
perturbation inequality (Equation 2.10), continuity, and measurability from Sections 2.2 and 2.3 of
Pathirana and Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».IsFaithfulOnStates`, `InPosFaithfulCone`: $\mathcal{P}(\mathbb{M}_D)$,
  composition closure, uniform trace lower bound on $\mathbb{S}_D$, and Borel measurability.
* `Papers.«arxiv-2509.08924».IsStrictlyPositiveSuperOp`: strict positivity on $\mathbb{S}_D$,
  adjoint symmetry (`isStrictlyPositiveSuperOp_adjoint_iff`), composition with
  $\mathcal{P}(\mathbb{M}_D)$, interior-state preservation, and Borel measurability.
* `Papers.«arxiv-2509.08924».projectiveAction`: projective state action $\varphi \cdot \rho$
  (Equation 2.7), composition law, quantitative perturbation bound (Equation 2.10), state-space
  continuity, and Borel measurability.

## Source correspondence

Corresponds to `Sections/2_prelim.tex`, Section
`\label{section:q_operations}` (Equations (2.6), (2.7), (2.10)) and Section
`\label{section:random_dynamics}` (`\label{prop:strict_positivity_starting_at_0}` observations).

-/

public section

open Filter Function Metric Set Topology Matrix Unitary
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2509_08924

private lemma continuous_sum_complex_posSuperOp {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℂ))
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma isOpen_forall_pos_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {F : X × Y → ℝ} (hF : Continuous F) :
    IsOpen {x : X | ∀ y ∈ K, 0 < F (x, y)} := by
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  have hopen_pair : IsOpen {p : X × Y | 0 < F p} := isOpen_lt continuous_const hF
  have hchoice : ∀ y : Y, y ∈ K →
      ∃ U : Set X, ∃ V : Set Y, IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y ∈ V ∧
        U ×ˢ V ⊆ {p : X × Y | 0 < F p} := by
    intro y hy
    obtain ⟨U, V, hU, hV, hxU, hyV, hsub⟩ :=
      isOpen_prod_iff.mp hopen_pair x₀ y (hx₀ y hy)
    exact ⟨U, V, hU, hxU, hV, hyV, hsub⟩
  classical
  choose U V hU hxU hV hyV hsub using hchoice
  obtain ⟨t, hcov⟩ :=
    hK.elim_finite_subcover (fun y : {y // y ∈ K} ↦ V y.1 y.2)
      (fun y ↦ hV y.1 y.2) (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyV y hy⟩)
  refine ⟨⋂ y ∈ t, U y.1 y.2, ?_,
    isOpen_biInter_finset fun (y : {y // y ∈ K}) _ ↦ hU y.1 y.2,
    Set.mem_iInter₂.mpr fun (y : {y // y ∈ K}) _ ↦ hxU y.1 y.2⟩
  intro x hx y hy
  obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (hcov hy)
  exact hsub z.1 z.2 ⟨Set.mem_iInter₂.mp hx z hzt, hyz⟩

private lemma norm_trace_le_traceNorm_of_isHermitian {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) :
    ‖H.trace‖ ≤ H.traceNorm := by
  classical
  let U : Matrix (Fin D) (Fin D) ℂ := hH.eigenvectorUnitary.1
  have htr : H.trace = ∑ i : Fin D, (hH.eigenvalues i : ℂ) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    change (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  rw [htr, hH.traceNorm_eq_sum_abs_eigenvalues]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]

lemma IsPositiveSuperOp.apply {D : ℕ} {φ : SuperOp D} (hφ : IsPositiveSuperOp φ)
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.PosSemidef) :
    (φ X).PosSemidef := by
  rw [isPositiveSuperOp_def] at hφ
  exact hφ hX

/-! ### 1. Faithful positive cone `𝒫(𝕄_D)` and strict positivity -/

/-- Faithfulness of $\varphi$ on $\mathbb{S}_D$: $\ker(\varphi) \cap \mathbb{S}_D = \emptyset$. -/
def IsFaithfulOnStates {D : ℕ} (φ : SuperOp D) : Prop :=
  ∀ ρ : DensityMatrix D, φ ρ.mat ≠ 0

lemma isFaithfulOnStates_def {D : ℕ} (φ : SuperOp D) :
    IsFaithfulOnStates φ = ∀ ρ : DensityMatrix D, φ ρ.mat ≠ 0 := by rfl

lemma IsFaithfulOnStates.apply {D : ℕ} {φ : SuperOp D} (hφ : IsFaithfulOnStates φ)
    (ρ : DensityMatrix D) : φ ρ.mat ≠ 0 := hφ ρ

/-- The positive cone $\mathcal{P}(\mathbb{M}_D)$ of positive super-operators with
$\ker(\varphi) \cap \mathbb{S}_D = \emptyset$. -/
def InPosFaithfulCone {D : ℕ} (φ : SuperOp D) : Prop :=
  IsPositiveSuperOp φ ∧ IsFaithfulOnStates φ

lemma inPosFaithfulCone_def {D : ℕ} (φ : SuperOp D) :
    InPosFaithfulCone φ = (IsPositiveSuperOp φ ∧ IsFaithfulOnStates φ) := by rfl

@[simp, grind =]
lemma inPosFaithfulCone_iff {D : ℕ} (φ : SuperOp D) :
    InPosFaithfulCone φ ↔ IsPositiveSuperOp φ ∧ IsFaithfulOnStates φ := by rfl

lemma InPosFaithfulCone.isPositive {D : ℕ} {φ : SuperOp D} (hφ : InPosFaithfulCone φ) :
    IsPositiveSuperOp φ := hφ.1

lemma InPosFaithfulCone.isFaithful {D : ℕ} {φ : SuperOp D} (hφ : InPosFaithfulCone φ) :
    IsFaithfulOnStates φ := hφ.2

lemma InPosFaithfulCone.posSemidef_apply {D : ℕ} {φ : SuperOp D} (hφ : InPosFaithfulCone φ)
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.PosSemidef) :
    (φ X).PosSemidef :=
  hφ.isPositive.apply hX

lemma InPosFaithfulCone.ne_zero_state {D : ℕ} {φ : SuperOp D} (hφ : InPosFaithfulCone φ)
    (ρ : DensityMatrix D) :
    φ ρ.mat ≠ 0 :=
  hφ.isFaithful.apply ρ

lemma InPosFaithfulCone.re_trace_pos {D : ℕ} {φ : SuperOp D} (hφ : InPosFaithfulCone φ)
    (ρ : DensityMatrix D) :
    0 < Complex.re (φ ρ.mat).trace := by
  have : NeZero D := ⟨ρ.pos_dim.ne'⟩
  simpa using re_hsInner_pos_of_posSemidef_of_posDef
    (hφ.posSemidef_apply ρ.posSemidef) (hφ.ne_zero_state ρ) Matrix.PosDef.one

lemma InPosFaithfulCone.trace_eq_ofReal_re {D : ℕ} {φ : SuperOp D} (hφ : InPosFaithfulCone φ)
    (ρ : DensityMatrix D) :
    (φ ρ.mat).trace = (Complex.re (φ ρ.mat).trace : ℂ) := by
  symm
  refine Complex.conj_eq_iff_re.mp ?_
  change star (φ ρ.mat).trace = (φ ρ.mat).trace
  rw [← Matrix.trace_conjTranspose, (hφ.posSemidef_apply ρ.posSemidef).isHermitian.eq]

lemma InPosFaithfulCone.trace_ne_zero {D : ℕ} {φ : SuperOp D} (hφ : InPosFaithfulCone φ)
    (ρ : DensityMatrix D) :
    (φ ρ.mat).trace ≠ 0 := by
  rw [hφ.trace_eq_ofReal_re ρ]
  exact Complex.ofReal_ne_zero.mpr (hφ.re_trace_pos ρ).ne'

lemma InPosFaithfulCone.re_trace_one_pos {D : ℕ} [NeZero D] {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) :
    0 < Complex.re (φ 1).trace := by
  have hD : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have h1 : (1 : Matrix (Fin D) (Fin D) ℂ) = (D : ℂ) • (maximallyMixedState D).mat := by
    rw [maximallyMixedState_mat, smul_smul, mul_inv_cancel₀ hD0, one_smul]
  rw [h1, φ.map_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul]
  exact mul_pos hD (hφ.re_trace_pos (maximallyMixedState D))

lemma InPosFaithfulCone.trace_one_eq_ofReal_re {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) :
    (φ 1).trace = (Complex.re (φ 1).trace : ℂ) := by
  symm
  refine Complex.conj_eq_iff_re.mp ?_
  change star (φ 1).trace = (φ 1).trace
  rw [← Matrix.trace_conjTranspose, (hφ.posSemidef_apply Matrix.PosSemidef.one).isHermitian.eq]

lemma InPosFaithfulCone.trace_one_ne_zero {D : ℕ} [NeZero D] {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) :
    (φ 1).trace ≠ 0 := by
  rw [hφ.trace_one_eq_ofReal_re]
  exact Complex.ofReal_ne_zero.mpr hφ.re_trace_one_pos.ne'

lemma InPosFaithfulCone.comp {D : ℕ} {φ ψ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hψ : InPosFaithfulCone ψ) :
    InPosFaithfulCone (φ.comp ψ) := by
  refine ⟨hφ.1.comp hψ.1, fun ρ ↦ ?_⟩
  obtain ⟨t, σ, ht, _, hψ_eq⟩ :=
    exists_densityMatrix_smul_of_posSemidef (hψ.posSemidef_apply ρ.posSemidef) (hψ.ne_zero_state ρ)
  rw [SuperOp.comp_apply, hψ_eq, φ.map_smul]
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (hφ.ne_zero_state σ)

/-- Uniform positivity bound $\inf_{\rho \in \mathbb{S}_D} \mathrm{Tr}(\varphi(\rho)) \ge \eta > 0$
for $\varphi \in \mathcal{P}(\mathbb{M}_D)$. -/
lemma InPosFaithfulCone.exists_lower_bound_re_trace {D : ℕ} [NeZero D] {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ : DensityMatrix D, η ≤ Complex.re (φ ρ.mat).trace := by
  have hcont : Continuous (fun ρ : DensityMatrix D ↦ Complex.re (φ ρ.mat).trace) := by
    refine Complex.continuous_re.comp ?_
    have hexp : ∀ ρ : DensityMatrix D, (φ ρ.mat).trace =
        ∑ i : Fin D, ∑ j : Fin D, ρ.mat i j * (φ (Matrix.single i j 1)).trace := by
      intro ρ
      conv_lhs => rw [matrix_eq_sum_single ρ.mat]
      rw [φ.map_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [φ.map_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [φ.map_smul, Matrix.trace_smul, smul_eq_mul]
    simp_rw [hexp]
    exact continuous_sum_complex_posSuperOp Finset.univ _ fun i _ ↦
      continuous_sum_complex_posSuperOp Finset.univ _ fun j _ ↦
        (continuous_densityMatrix_entry D i j).mul continuous_const
  obtain ⟨ρ₀, _, hmin⟩ :=
    (isCompact_univ (X := DensityMatrix D)).exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨Complex.re (φ ρ₀.mat).trace, hφ.re_trace_pos ρ₀, fun ρ ↦ hmin (Set.mem_univ ρ)⟩

lemma measurableSet_inPosFaithfulCone (D : ℕ) :
    MeasurableSet {φ : SuperOp D | InPosFaithfulCone φ} := by
  have heq : {φ : SuperOp D | InPosFaithfulCone φ} =
      {φ : SuperOp D | IsPositiveSuperOp φ} ∩
      {φ : SuperOp D | ∀ ρ ∈ (Set.univ : Set (DensityMatrix D)),
        0 < Complex.re (φ ρ.mat).trace} := by
    ext φ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, forall_const]
    refine ⟨fun hφ ↦ ⟨hφ.1, hφ.re_trace_pos⟩, fun ⟨hpos, htr⟩ ↦ ⟨hpos, fun ρ h0 ↦ ?_⟩⟩
    have h := htr ρ
    simp [h0] at h
  rw [heq]
  refine (isClosed_isPositiveSuperOp D).measurableSet.inter ?_
  refine (isOpen_forall_pos_of_isCompact (X := SuperOp D)
    (isCompact_univ (X := DensityMatrix D))
    (F := fun p ↦ Complex.re (p.1 p.2.mat).trace) ?_).measurableSet
  refine Complex.continuous_re.comp ?_
  have hexp : ∀ p : SuperOp D × DensityMatrix D,
      (p.1 p.2.mat).trace =
        ∑ i : Fin D, ∑ j : Fin D, p.2.mat i j * (p.1 (Matrix.single i j 1)).trace := by
    intro p
    conv_lhs => rw [matrix_eq_sum_single p.2.mat]
    rw [p.1.map_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p.1.map_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [p.1.map_smul, Matrix.trace_smul, smul_eq_mul]
  simp_rw [hexp]
  exact continuous_sum_complex_posSuperOp Finset.univ _ fun i _ ↦
    continuous_sum_complex_posSuperOp Finset.univ _ fun j _ ↦
      ((continuous_densityMatrix_entry D i j).comp continuous_snd).mul
        ((continuous_superOp_trace_apply (Matrix.single i j 1)).comp continuous_fst)

/-- A super-operator $\varphi$ is strictly positive (positivity improving) if $\varphi(\rho) > 0$
is positive definite for every $\rho \in \mathbb{S}_D$. -/
def IsStrictlyPositiveSuperOp {D : ℕ} (φ : SuperOp D) : Prop :=
  ∀ ρ : DensityMatrix D, (φ ρ.mat).PosDef

lemma isStrictlyPositiveSuperOp_def {D : ℕ} (φ : SuperOp D) :
    IsStrictlyPositiveSuperOp φ = ∀ ρ : DensityMatrix D, (φ ρ.mat).PosDef := by rfl

lemma IsStrictlyPositiveSuperOp.apply {D : ℕ} {φ : SuperOp D}
    (hφ : IsStrictlyPositiveSuperOp φ) (ρ : DensityMatrix D) :
    (φ ρ.mat).PosDef :=
  hφ ρ

/-- Equivalence of strict positivity on $\mathbb{S}_D$ with strict positivity on all nonzero PSD
matrices. -/
lemma isStrictlyPositiveSuperOp_iff_forall_posSemidef {D : ℕ} (φ : SuperOp D) :
    IsStrictlyPositiveSuperOp φ ↔
      ∀ ⦃X : Matrix (Fin D) (Fin D) ℂ⦄, X.PosSemidef → X ≠ 0 → (φ X).PosDef := by
  refine ⟨fun h X hX hX0 ↦ ?_, fun h ρ ↦ h ρ.posSemidef ?_⟩
  · obtain ⟨t, ρ, ht, _, rfl⟩ := exists_densityMatrix_smul_of_posSemidef hX hX0
    rw [φ.map_smul]
    have hsmul : (t : ℂ) • φ ρ.mat = t • φ ρ.mat := by ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact (h.apply ρ).smul ht
  · intro h0
    have htr := ρ.trace_eq_one
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr

lemma IsStrictlyPositiveSuperOp.inPosFaithfulCone {D : ℕ} {φ : SuperOp D}
    (hφ : IsStrictlyPositiveSuperOp φ) :
    InPosFaithfulCone φ := by
  refine ⟨(isPositiveSuperOp_iff_forall_state φ).mpr fun ρ ↦ (hφ.apply ρ).posSemidef,
    fun ρ h0 ↦ ?_⟩
  obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp ρ.pos_dim
  have hd := (hφ.apply ρ).diag_pos (i := i₀)
  rw [h0, Matrix.zero_apply] at hd
  exact (lt_irrefl (0 : ℂ)) hd

private lemma posDef_of_forall_state_re_hsInner_pos {D : ℕ} {M : Matrix (Fin D) (Fin D) ℂ}
    (hM : M.IsHermitian) (h : ∀ δ : DensityMatrix D, 0 < Complex.re (hsInner δ.mat M)) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun x hx ↦ ?_
  have hnorm_pos : 0 < ∑ i : Fin D, ‖x i‖ ^ 2 := by
    by_contra! hle
    have h0 : ∑ i : Fin D, ‖x i‖ ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖x i‖)).mp h0
    exact hx (funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hi0 i (Finset.mem_univ i))))
  set S : ℝ := ∑ i : Fin D, ‖x i‖ ^ 2
  let δ : DensityMatrix D :=
    DensityMatrix.mkOfPosSemidef (((S⁻¹ : ℝ) : ℂ) • outerProductMatrix x)
      (by
        have hsm : ((S⁻¹ : ℝ) : ℂ) • outerProductMatrix x =
            (S⁻¹ : ℝ) • outerProductMatrix x := by ext i j; simp [Complex.real_smul]
        rw [hsm]
        exact (outerProductMatrix_posSemidef x).smul (inv_nonneg.mpr hnorm_pos.le))
      (by
        rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace]
        have htr_op : (∑ i : Fin D, outerProductMatrix x i i) = (S : ℂ) := by
          simp only [outerProductMatrix_apply, Complex.star_def, Complex.mul_conj',
            ← Complex.ofReal_pow, ← Complex.ofReal_sum, S]
        simp only [Matrix.diag_apply]
        rw [htr_op, ← Complex.ofReal_mul, inv_mul_cancel₀ hnorm_pos.ne', Complex.ofReal_one])
  have hquad : star x ⬝ᵥ M *ᵥ x = (S : ℂ) * hsInner δ.mat M := by
    rw [← hsInner_outerProductMatrix_left]
    have hδm : outerProductMatrix x = (S : ℂ) • δ.mat := by
      simp only [δ, DensityMatrix.mkOfPosSemidef_mat, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hnorm_pos.ne', Complex.ofReal_one, one_smul]
    conv_lhs => rw [hδm]
    rw [hsInner_smul_left, Complex.conj_ofReal]
  rw [Complex.pos_iff]
  refine ⟨?_, (im_dotProduct_mulVec_of_isHermitian hM x).symm⟩
  rw [hquad, Complex.re_ofReal_mul]
  exact mul_pos hnorm_pos (h δ)

/-- Pairing characterization of strict positivity: $\varphi$ is strictly positive iff $\varphi$
is positive and $\mathrm{Re}\,\langle \delta, \varphi(\rho) \rangle > 0$ for all
$\delta, \rho \in \mathbb{S}_D$. -/
lemma isStrictlyPositiveSuperOp_iff_re_hsInner_pos {D : ℕ} (φ : SuperOp D) :
    IsStrictlyPositiveSuperOp φ ↔
      IsPositiveSuperOp φ ∧ ∀ δ ρ : DensityMatrix D, 0 < Complex.re (hsInner δ.mat (φ ρ.mat)) := by
  refine ⟨fun hφ ↦ ⟨hφ.inPosFaithfulCone.1, fun δ ρ ↦ ?_⟩, fun ⟨hpos, hpair⟩ ρ ↦
    posDef_of_forall_state_re_hsInner_pos (hpos.apply ρ.posSemidef).isHermitian fun δ ↦ hpair δ ρ⟩
  have hδ0 : δ.mat ≠ 0 := by
    intro h0
    have htr := δ.trace_eq_one
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  exact re_hsInner_pos_of_posSemidef_of_posDef δ.posSemidef hδ0 (hφ.apply ρ)

/-- Adjoint duality of strict positivity: $\varphi^\dagger$ is strictly positive iff $\varphi$
is strictly positive. -/
theorem isStrictlyPositiveSuperOp_adjoint_iff {D : ℕ} (φ : SuperOp D) :
    IsStrictlyPositiveSuperOp (superOpAdjoint φ) ↔ IsStrictlyPositiveSuperOp φ := by
  rw [isStrictlyPositiveSuperOp_iff_re_hsInner_pos, isStrictlyPositiveSuperOp_iff_re_hsInner_pos,
    isPositiveSuperOp_adjoint_iff]
  refine and_congr_right fun _ ↦ ⟨fun h δ ρ ↦ ?_, fun h δ ρ ↦ ?_⟩
  · have h1 := h ρ δ
    have hconj : Complex.re (hsInner ρ.mat (superOpAdjoint φ δ.mat)) =
        Complex.re (hsInner δ.mat (φ ρ.mat)) := by
      rw [← hsInner_superOp_apply, ← hsInner_conj_symm δ.mat (φ ρ.mat), Complex.conj_re]
    linarith
  · have h1 := h ρ δ
    have hconj : Complex.re (hsInner δ.mat (superOpAdjoint φ ρ.mat)) =
        Complex.re (hsInner ρ.mat (φ δ.mat)) := by
      rw [← hsInner_superOp_apply, ← hsInner_conj_symm ρ.mat (φ δ.mat), Complex.conj_re]
    linarith

/-- Composition of a strictly positive super-operator after $\psi \in \mathcal{P}(\mathbb{M}_D)$ is
strictly positive. -/
lemma IsStrictlyPositiveSuperOp.comp_inPosFaithfulCone {D : ℕ} {φ ψ : SuperOp D}
    (hφ : IsStrictlyPositiveSuperOp φ) (hψ : InPosFaithfulCone ψ) :
    IsStrictlyPositiveSuperOp (φ.comp ψ) := by
  intro ρ
  rw [SuperOp.comp_apply]
  exact (isStrictlyPositiveSuperOp_iff_forall_posSemidef φ).mp hφ
    (hψ.posSemidef_apply ρ.posSemidef) (hψ.ne_zero_state ρ)

/-- Composition of $\varphi \in \mathcal{P}(\mathbb{M}_D)$ with $\varphi^\dagger \in
\mathcal{P}(\mathbb{M}_D)$ after a strictly positive $\psi$ is strictly positive. -/
lemma InPosFaithfulCone.comp_isStrictlyPositiveSuperOp {D : ℕ} {φ ψ : SuperOp D}
    (hφ_adj : InPosFaithfulCone (superOpAdjoint φ)) (hψ : IsStrictlyPositiveSuperOp ψ) :
    IsStrictlyPositiveSuperOp (φ.comp ψ) := by
  rw [← isStrictlyPositiveSuperOp_adjoint_iff, superOpAdjoint_comp]
  exact ((isStrictlyPositiveSuperOp_adjoint_iff ψ).mpr hψ).comp_inPosFaithfulCone hφ_adj

/-- If $\varphi$ is positive and $\varphi^\dagger \in \mathcal{P}(\mathbb{M}_D)$, then $\varphi$
maps every interior state $\delta \in \mathbb{S}_D^\circ$ to a positive definite matrix. -/
lemma IsPositiveSuperOp.posDef_of_adjoint_inPosFaithfulCone {D : ℕ} {φ : SuperOp D}
    (hφ : IsPositiveSuperOp φ) (hφ_adj : InPosFaithfulCone (superOpAdjoint φ))
    {δ : DensityMatrix D} (hδ : IsInteriorState δ) :
    (φ δ.mat).PosDef := by
  refine posDef_of_forall_state_re_hsInner_pos (hφ.apply δ.posSemidef).isHermitian fun ρ ↦ ?_
  have hadj : hsInner ρ.mat (φ δ.mat) = hsInner (superOpAdjoint φ ρ.mat) δ.mat := by
    have h := hsInner_superOp_apply (superOpAdjoint φ) ρ.mat δ.mat
    rw [superOpAdjoint_involutive] at h
    exact h.symm
  rw [hadj]
  exact re_hsInner_pos_of_posSemidef_of_posDef (hφ_adj.posSemidef_apply ρ.posSemidef)
    (hφ_adj.ne_zero_state ρ) ((isInteriorState_iff δ).mp hδ)

lemma measurableSet_isStrictlyPositiveSuperOp (D : ℕ) :
    MeasurableSet {φ : SuperOp D | IsStrictlyPositiveSuperOp φ} := by
  have heq : {φ : SuperOp D | IsStrictlyPositiveSuperOp φ} =
      {φ : SuperOp D | IsPositiveSuperOp φ} ∩
      {φ : SuperOp D | ∀ p ∈ (Set.univ : Set (DensityMatrix D)) ×ˢ
        (Set.univ : Set (DensityMatrix D)), 0 < Complex.re (hsInner p.1.mat (φ p.2.mat))} := by
    ext φ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_self,
      forall_const, Prod.forall]
    exact isStrictlyPositiveSuperOp_iff_re_hsInner_pos φ
  rw [heq]
  refine (isClosed_isPositiveSuperOp D).measurableSet.inter ?_
  have hK : IsCompact ((Set.univ : Set (DensityMatrix D)) ×ˢ (Set.univ : Set (DensityMatrix D))) :=
    (isCompact_univ (X := DensityMatrix D)).prod (isCompact_univ (X := DensityMatrix D))
  refine (isOpen_forall_pos_of_isCompact (X := SuperOp D) hK
    (F := fun q ↦ Complex.re (hsInner q.2.1.mat (q.1 q.2.2.mat))) ?_).measurableSet
  refine Complex.continuous_re.comp ?_
  have hexp : ∀ q : SuperOp D × (DensityMatrix D × DensityMatrix D),
      hsInner q.2.1.mat (q.1 q.2.2.mat) =
        ∑ l : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ i : Fin D,
          star (q.2.1.mat i l) * q.2.2.mat j k * q.1 (Matrix.single j k 1) i l := by
    intro ⟨φ, δ, ρ⟩
    conv_lhs => rw [matrix_eq_sum_single ρ.mat]
    rw [hsInner_def, Matrix.trace]
    simp only [φ.map_sum, φ.map_smul, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hexp]
  exact continuous_sum_complex_posSuperOp Finset.univ _ fun l _ ↦
    continuous_sum_complex_posSuperOp Finset.univ _ fun j _ ↦
      continuous_sum_complex_posSuperOp Finset.univ _ fun k _ ↦
        continuous_sum_complex_posSuperOp Finset.univ _ fun i _ ↦
          (((continuous_star.comp
            ((continuous_densityMatrix_entry D i l).comp (continuous_fst.comp continuous_snd))).mul
              ((continuous_densityMatrix_entry D j k).comp
                (continuous_snd.comp continuous_snd))).mul
            ((continuous_superOp_apply_entry (Matrix.single j k 1) i l).comp continuous_fst))

/-! ### 2. Projective action on quantum states -/

/-- Projective action $\varphi \cdot \rho = \frac{1}{\mathrm{Tr}(\varphi(\rho))} \varphi(\rho)$ of a
super-operator on $\mathbb{S}_D$, returning $\rho$ outside the positive nonzero domain so random
integrands remain total on null sets. -/
noncomputable def projectiveAction {D : ℕ} (φ : SuperOp D) (ρ : DensityMatrix D) :
    DensityMatrix D := by
  classical
  exact if h : (φ ρ.mat).PosSemidef ∧ φ ρ.mat ≠ 0 then
    DensityMatrix.mkOfPosSemidef (((Complex.re (φ ρ.mat).trace)⁻¹ : ℝ) • φ ρ.mat)
      (by
        have hpos_tr : 0 < Complex.re (φ ρ.mat).trace := by
          have : NeZero D := ⟨ρ.pos_dim.ne'⟩
          simpa using re_hsInner_pos_of_posSemidef_of_posDef h.1 h.2 Matrix.PosDef.one
        exact h.1.smul (inv_nonneg.mpr hpos_tr.le))
      (by
        set r : ℝ := Complex.re (φ ρ.mat).trace with hr_def
        have hpos_tr : 0 < r := by
          have : NeZero D := ⟨ρ.pos_dim.ne'⟩
          simpa [hr_def] using re_hsInner_pos_of_posSemidef_of_posDef h.1 h.2 Matrix.PosDef.one
        have htr_real : (φ ρ.mat).trace = (r : ℂ) :=
          (Complex.conj_eq_iff_re.mp (by
            change star (φ ρ.mat).trace = (φ ρ.mat).trace
            rw [← Matrix.trace_conjTranspose, h.1.isHermitian.eq])).symm
        have hsm : (r⁻¹ : ℝ) • φ ρ.mat = ((r⁻¹ : ℝ) : ℂ) • φ ρ.mat := by
          ext i j; simp [Complex.real_smul]
        rw [hsm, Matrix.trace_smul, smul_eq_mul, htr_real, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hpos_tr.ne', Complex.ofReal_one])
  else ρ

lemma projectiveAction_mat_of_posSemidef_ne_zero {D : ℕ} {φ : SuperOp D} {ρ : DensityMatrix D}
    (hpos : (φ ρ.mat).PosSemidef) (hne : φ ρ.mat ≠ 0) :
    (projectiveAction φ ρ).mat = ((φ ρ.mat).trace)⁻¹ • φ ρ.mat := by
  set r : ℝ := Complex.re (φ ρ.mat).trace
  have htr_real : (φ ρ.mat).trace = (r : ℂ) :=
    (Complex.conj_eq_iff_re.mp (by
      change star (φ ρ.mat).trace = (φ ρ.mat).trace
      rw [← Matrix.trace_conjTranspose, hpos.isHermitian.eq])).symm
  have hact : (projectiveAction φ ρ).mat = (r⁻¹ : ℝ) • φ ρ.mat := by
    rw [projectiveAction]
    split_ifs with hc
    · rw [DensityMatrix.mkOfPosSemidef_mat]
    · exact False.elim (hc ⟨hpos, hne⟩)
  rw [hact, htr_real, ← Complex.ofReal_inv]
  ext i j
  simp [Complex.real_smul]

private lemma projectiveAction_eq_self_of_not {D : ℕ} {φ : SuperOp D} {ρ : DensityMatrix D}
    (hnot : ¬ ((φ ρ.mat).PosSemidef ∧ φ ρ.mat ≠ 0)) :
    projectiveAction φ ρ = ρ := by
  rw [projectiveAction]
  split_ifs
  rfl

/-- Exact formula $(\varphi \cdot \rho) = \frac{1}{\mathrm{Tr}(\varphi(\rho))} \varphi(\rho)$ for
$\varphi \in \mathcal{P}(\mathbb{M}_D)$. -/
lemma InPosFaithfulCone.projectiveAction_mat {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (ρ : DensityMatrix D) :
    (projectiveAction φ ρ).mat = ((φ ρ.mat).trace)⁻¹ • φ ρ.mat :=
  projectiveAction_mat_of_posSemidef_ne_zero (hφ.posSemidef_apply ρ.posSemidef) (hφ.ne_zero_state ρ)

lemma InPosFaithfulCone.projectiveAction_mat_re {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (ρ : DensityMatrix D) :
    (projectiveAction φ ρ).mat = (((Complex.re (φ ρ.mat).trace)⁻¹ : ℝ) : ℂ) • φ ρ.mat := by
  have h := hφ.trace_eq_ofReal_re ρ
  rw [hφ.projectiveAction_mat ρ]
  congr 1
  rw [h, Complex.ofReal_inv]
  simp [Complex.ofReal_re]

lemma InPosFaithfulCone.trace_smul_projectiveAction_mat {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (ρ : DensityMatrix D) :
    (φ ρ.mat).trace • (projectiveAction φ ρ).mat = φ ρ.mat := by
  rw [hφ.projectiveAction_mat ρ, smul_smul, mul_inv_cancel₀ (hφ.trace_ne_zero ρ), one_smul]

/-- Composition law $(\varphi \circ \psi) \cdot \rho = \varphi \cdot (\psi \cdot \rho)$ for
$\varphi, \psi \in \mathcal{P}(\mathbb{M}_D)$. -/
lemma InPosFaithfulCone.projectiveAction_comp {D : ℕ} {φ ψ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hψ : InPosFaithfulCone ψ) (ρ : DensityMatrix D) :
    projectiveAction (φ.comp ψ) ρ = projectiveAction φ (projectiveAction ψ ρ) := by
  ext1
  have hcomp := hφ.comp hψ
  rw [hcomp.projectiveAction_mat ρ, hφ.projectiveAction_mat (projectiveAction ψ ρ),
    hψ.projectiveAction_mat ρ, SuperOp.comp_apply, φ.map_smul, Matrix.trace_smul, smul_eq_mul,
    mul_inv, smul_smul]
  congr 1
  field_simp [hψ.trace_ne_zero ρ, hcomp.trace_ne_zero ρ]

/-- Projective action of the maximally mixed state equals normalized action on $\mathbb{I}_D$. -/
lemma InPosFaithfulCone.projectiveAction_maximallyMixedState_mat {D : ℕ} [NeZero D]
    {φ : SuperOp D} (hφ : InPosFaithfulCone φ) :
    (projectiveAction φ (maximallyMixedState D)).mat = ((φ 1).trace)⁻¹ • φ 1 := by
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  rw [hφ.projectiveAction_mat (maximallyMixedState D), maximallyMixedState_mat, φ.map_smul,
    Matrix.trace_smul, smul_eq_mul, mul_inv, smul_smul]
  congr 1
  field_simp [hD0, hφ.trace_one_ne_zero]

lemma IsStrictlyPositiveSuperOp.isInteriorState_projectiveAction {D : ℕ} {φ : SuperOp D}
    (hφ : IsStrictlyPositiveSuperOp φ) (ρ : DensityMatrix D) :
    IsInteriorState (projectiveAction φ ρ) := by
  have hcone := hφ.inPosFaithfulCone
  rw [isInteriorState_iff, hcone.projectiveAction_mat_re ρ]
  have hsm : (((Complex.re (φ ρ.mat).trace)⁻¹ : ℝ) : ℂ) • φ ρ.mat =
      ((Complex.re (φ ρ.mat).trace)⁻¹ : ℝ) • φ ρ.mat := by ext i j; simp [Complex.real_smul]
  rw [hsm]
  exact (hφ.apply ρ).smul (inv_pos.mpr (hcone.re_trace_pos ρ))

lemma InPosFaithfulCone.isInteriorState_projectiveAction_of_adjoint {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hφ_adj : InPosFaithfulCone (superOpAdjoint φ))
    {δ : DensityMatrix D} (hδ : IsInteriorState δ) :
    IsInteriorState (projectiveAction φ δ) := by
  rw [isInteriorState_iff, hφ.projectiveAction_mat_re δ]
  have hsm : (((Complex.re (φ δ.mat).trace)⁻¹ : ℝ) : ℂ) • φ δ.mat =
      ((Complex.re (φ δ.mat).trace)⁻¹ : ℝ) • φ δ.mat := by ext i j; simp [Complex.real_smul]
  rw [hsm]
  exact (hφ.1.posDef_of_adjoint_inPosFaithfulCone hφ_adj hδ).smul (inv_pos.mpr (hφ.re_trace_pos δ))

private lemma traceNorm_normalized_sub_le {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha_eq : a = Complex.re A.trace) (hb_eq : b = Complex.re B.trace)
    (hunit : (((a⁻¹ : ℝ) : ℂ) • A).traceNorm = 1) :
    (((a⁻¹ : ℝ) : ℂ) • A - ((b⁻¹ : ℝ) : ℂ) • B).traceNorm ≤
      b⁻¹ * (2 * (A - B).traceNorm) := by
  have hident :
      ((a⁻¹ : ℝ) : ℂ) • A - ((b⁻¹ : ℝ) : ℂ) • B =
        ((b⁻¹ : ℝ) : ℂ) • ((A - B) + ((b - a : ℝ) : ℂ) • (((a⁻¹ : ℝ) : ℂ) • A)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_sub]
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp [ha0, hb0]; ring
  rw [hident, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb.le)
  have htri : ((A - B) + ((b - a : ℝ) : ℂ) • (((a⁻¹ : ℝ) : ℂ) • A)).traceNorm ≤
      (A - B).traceNorm + |a - b| := by
    calc ((A - B) + ((b - a : ℝ) : ℂ) • (((a⁻¹ : ℝ) : ℂ) • A)).traceNorm
        ≤ (A - B).traceNorm + (((b - a : ℝ) : ℂ) • (((a⁻¹ : ℝ) : ℂ) • A)).traceNorm :=
          Matrix.traceNorm_add_le _ _
      _ = (A - B).traceNorm + |a - b| := by
          rw [Matrix.traceNorm_smul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_sub_comm]
  have htr_diff : |a - b| ≤ (A - B).traceNorm := by
    have hab : a - b = Complex.re (A - B).trace := by simp [ha_eq, hb_eq, Matrix.trace_sub]
    rw [hab]
    exact (Complex.abs_re_le_norm _).trans
      (norm_trace_le_traceNorm_of_isHermitian (hA.isHermitian.sub hB.isHermitian))
  linarith

/-- Quantitative perturbation inequality for the projective action:
$\|\psi \cdot \rho - \varphi \cdot \rho\|_1 \le \frac{2}{\eta} \|\psi - \varphi\|_{1 \to 1}$
whenever $\mathrm{Tr}(\varphi(\rho)) \ge \eta > 0$. -/
lemma InPosFaithfulCone.dist_projectiveAction_le {D : ℕ} {φ ψ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hψ : InPosFaithfulCone ψ) (ρ : DensityMatrix D)
    {η : ℝ} (hη_pos : 0 < η) (hη : η ≤ Complex.re (φ ρ.mat).trace) :
    dist (projectiveAction ψ ρ) (projectiveAction φ ρ) ≤ (2 / η) * ‖ψ - φ‖ := by
  rw [DensityMatrix.dist_eq, hψ.projectiveAction_mat_re ρ, hφ.projectiveAction_mat_re ρ]
  have h1 := traceNorm_normalized_sub_le (hψ.posSemidef_apply ρ.posSemidef)
    (hφ.posSemidef_apply ρ.posSemidef) (hψ.re_trace_pos ρ) (hφ.re_trace_pos ρ) rfl rfl
    (by rw [← hψ.projectiveAction_mat_re ρ]; exact (projectiveAction ψ ρ).traceNorm_eq_one)
  have h2 : (Complex.re (φ ρ.mat).trace)⁻¹ * (2 * (ψ ρ.mat - φ ρ.mat).traceNorm) ≤
      η⁻¹ * (2 * ‖ψ - φ‖) :=
    mul_le_mul (inv_anti₀ hη_pos hη)
      (mul_le_mul_of_nonneg_left ((ψ - φ).traceNorm_apply_state_le ρ) zero_le_two)
      (mul_nonneg zero_le_two (Matrix.traceNorm_nonneg _)) (inv_nonneg.mpr hη_pos.le)
  exact h1.trans (h2.trans_eq (by ring))

/-- Continuity of the state map $\rho \mapsto \varphi \cdot \rho$ for
$\varphi \in \mathcal{P}(\mathbb{M}_D)$. -/
lemma InPosFaithfulCone.continuous_projectiveAction {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) :
    Continuous (projectiveAction φ) := by
  by_cases hD0 : D = 0
  · subst hD0
    refine Metric.continuous_iff.mpr fun ρ _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩
    exact False.elim (Nat.not_lt_zero 0 ρ.pos_dim)
  · have : NeZero D := ⟨hD0⟩
    obtain ⟨η, hη_pos, hη⟩ := hφ.exists_lower_bound_re_trace
    refine Metric.continuous_iff.mpr fun ρ ε hε ↦ ?_
    have hden : 0 < 2 * ‖φ‖ + 1 := by positivity
    refine ⟨(η * ε) / (2 * ‖φ‖ + 1), div_pos (mul_pos hη_pos hε) hden, fun δ hδ ↦ ?_⟩
    rw [DensityMatrix.dist_eq, hφ.projectiveAction_mat_re δ, hφ.projectiveAction_mat_re ρ]
    have h1 := traceNorm_normalized_sub_le (hφ.posSemidef_apply δ.posSemidef)
      (hφ.posSemidef_apply ρ.posSemidef) (hφ.re_trace_pos δ) (hφ.re_trace_pos ρ) rfl rfl
      (by rw [← hφ.projectiveAction_mat_re δ]; exact (projectiveAction φ δ).traceNorm_eq_one)
    have hdiff : 2 * (φ δ.mat - φ ρ.mat).traceNorm ≤ (2 * ‖φ‖ + 1) * dist δ ρ := by
      have hle : (φ δ.mat - φ ρ.mat).traceNorm ≤ ‖φ‖ * dist δ ρ := by
        rw [← φ.map_sub, DensityMatrix.dist_eq]
        exact φ.traceNorm_apply_le (δ.mat - ρ.mat)
      nlinarith [dist_nonneg (x := δ) (y := ρ)]
    have h2 : (Complex.re (φ ρ.mat).trace)⁻¹ * (2 * (φ δ.mat - φ ρ.mat).traceNorm) ≤
        η⁻¹ * ((2 * ‖φ‖ + 1) * dist δ ρ) :=
      mul_le_mul (inv_anti₀ hη_pos (hη ρ)) hdiff
        (mul_nonneg zero_le_two (Matrix.traceNorm_nonneg _)) (inv_nonneg.mpr hη_pos.le)
    have h3 : η⁻¹ * ((2 * ‖φ‖ + 1) * dist δ ρ) <
        η⁻¹ * ((2 * ‖φ‖ + 1) * ((η * ε) / (2 * ‖φ‖ + 1))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hδ hden) (inv_pos.mpr hη_pos)
    have h4 : η⁻¹ * ((2 * ‖φ‖ + 1) * ((η * ε) / (2 * ‖φ‖ + 1))) = ε := by
      rw [mul_div_cancel₀ _ hden.ne', ← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul]
    exact (h1.trans h2).trans_lt (h3.trans_eq h4)

/-- Borel measurability of $\varphi \mapsto \varphi \cdot \rho$ on $\mathcal{L}(\mathbb{M}_D)$. -/
lemma measurable_projectiveAction_left {D : ℕ} (ρ : DensityMatrix D) :
    Measurable (fun φ : SuperOp D ↦ projectiveAction φ ρ) := by
  classical
  let E : Set (SuperOp D) := {φ : SuperOp D | (φ ρ.mat).PosSemidef ∧ φ ρ.mat ≠ 0}
  have hE_meas : MeasurableSet E := by
    have h1 : IsClosed {φ : SuperOp D | (φ ρ.mat).PosSemidef} := by
      have heq : {φ : SuperOp D | (φ ρ.mat).PosSemidef} =
          (⋂ (i : Fin D), ⋂ (j : Fin D), {φ : SuperOp D | star (φ ρ.mat j i) = φ ρ.mat i j}) ∩
          (⋂ y : Fin D → ℂ, {φ : SuperOp D | 0 ≤ Complex.re (star y ⬝ᵥ φ ρ.mat *ᵥ y)}) := by
        ext φ
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        refine ⟨fun h ↦ ⟨fun i j ↦ congrFun (congrFun h.isHermitian.eq i) j,
          fun y ↦ (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg y)).1⟩, fun ⟨hh, hq⟩ ↦ ?_⟩
        have hherm : (φ ρ.mat).IsHermitian := by ext i j; exact hh i j
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun y ↦ ?_
        rw [Complex.nonneg_iff]
        exact ⟨hq y, (im_dotProduct_mulVec_of_isHermitian hherm y).symm⟩
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq (continuous_star.comp (continuous_superOp_apply_entry ρ.mat j i))
            (continuous_superOp_apply_entry ρ.mat i j))
        (isClosed_iInter fun y ↦ isClosed_le continuous_const (Complex.continuous_re.comp ?_))
      simp only [dotProduct, mulVec]
      exact continuous_sum_complex_posSuperOp Finset.univ _ fun i _ ↦ continuous_const.mul
        (continuous_sum_complex_posSuperOp Finset.univ _ fun j _ ↦
          (continuous_superOp_apply_entry ρ.mat i j).mul continuous_const)
    have h2 : IsOpen {φ : SuperOp D | φ ρ.mat ≠ 0} :=
      isOpen_compl_iff.mpr (isClosed_eq (continuous_superOp_apply ρ.mat) continuous_const)
    exact h1.measurableSet.inter h2.measurableSet
  have hcontE : ContinuousOn (fun φ : SuperOp D ↦ projectiveAction φ ρ) E := by
    intro φ hφ
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hC : 0 < (D * D + 1 : ℝ) := by positivity
    have hpi : ∀ i j : Fin D,
        ContinuousWithinAt (fun ψ : SuperOp D ↦ (projectiveAction ψ ρ).mat i j) E φ :=
      fun i j ↦ by
        have hheq : Set.EqOn (fun ψ : SuperOp D ↦ (projectiveAction ψ ρ).mat i j)
            (fun ψ : SuperOp D ↦ ((Complex.re (ψ ρ.mat).trace : ℂ))⁻¹ * ψ ρ.mat i j) E := by
          intro ψ hψ
          have htr_real : (ψ ρ.mat).trace = (Complex.re (ψ ρ.mat).trace : ℂ) :=
            (Complex.conj_eq_iff_re.mp (by
              change star (ψ ρ.mat).trace = (ψ ρ.mat).trace
              rw [← Matrix.trace_conjTranspose, hψ.1.isHermitian.eq])).symm
          have hm := congrFun (congrFun (projectiveAction_mat_of_posSemidef_ne_zero hψ.1 hψ.2) i) j
          dsimp only
          rw [hm, Matrix.smul_apply, smul_eq_mul, htr_real]
          simp [Complex.ofReal_re]
        have hpos_tr : 0 < Complex.re (φ ρ.mat).trace := by
          have : NeZero D := ⟨ρ.pos_dim.ne'⟩
          simpa using re_hsInner_pos_of_posSemidef_of_posDef hφ.1 hφ.2 Matrix.PosDef.one
        have hc1 : ContinuousAt (fun ψ : SuperOp D ↦ ((Complex.re (ψ ρ.mat).trace : ℂ))⁻¹) φ :=
          (Complex.continuous_ofReal.comp
            (Complex.continuous_re.comp (continuous_superOp_trace_apply ρ.mat))).continuousAt.inv₀
              (Complex.ofReal_ne_zero.mpr hpos_tr.ne')
        have hc2 : ContinuousAt (fun ψ : SuperOp D ↦ ψ ρ.mat i j) φ :=
          (continuous_superOp_apply_entry ρ.mat i j).continuousAt
        exact (hc1.mul hc2).continuousWithinAt.congr hheq (hheq hφ)
    have hball : ∀ i j : Fin D, ∃ δ > 0, ∀ ψ ∈ E, dist ψ φ < δ →
        ‖(projectiveAction ψ ρ).mat i j - (projectiveAction φ ρ).mat i j‖ <
          ε / (D * D + 1) := by
      intro i j
      obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hpi i j)
        (ε / (D * D + 1)) (div_pos hε hC)
      exact ⟨δ, hδ, fun ψ hψE hdist ↦ by simpa [Complex.dist_eq] using hb hψE hdist⟩
    by_cases hD0 : D = 0
    · subst hD0
      exact False.elim (Nat.not_lt_zero 0 ρ.pos_dim)
    · have hne_univ : (Finset.univ : Finset (Fin D × Fin D)).Nonempty := by
        have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hD0)
        exact Finset.univ_nonempty
      choose δf hδf_pos hδf using fun p : Fin D × Fin D ↦ hball p.1 p.2
      let δ₀ : ℝ := Finset.univ.inf' hne_univ δf
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne_univ).mpr fun p _ ↦ hδf_pos p
      refine ⟨δ₀, hδ₀_pos, fun {ψ} hψE hdist ↦ ?_⟩
      rw [DensityMatrix.dist_eq]
      have hle1 := traceNorm_le_sum_norm_entry
        ((projectiveAction ψ ρ).mat - (projectiveAction φ ρ).mat)
      have hle2 : ∑ i : Fin D, ∑ j : Fin D,
          ‖((projectiveAction ψ ρ).mat - (projectiveAction φ ρ).mat) i j‖ ≤
          ∑ _i : Fin D, ∑ _j : Fin D, (ε / (D * D + 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [Matrix.sub_apply]
        exact (hδf (i, j) ψ hψE
          (hdist.trans_le (Finset.inf'_le δf (Finset.mem_univ (i, j))))).le
      have hsum : (∑ _i : Fin D, ∑ _j : Fin D, (ε / (D * D + 1))) =
          (D * D : ℝ) * (ε / (D * D + 1)) := by simp [mul_assoc]
      have hlt : (D * D : ℝ) * (ε / (D * D + 1)) < ε := by
        have h1 : (D * D : ℝ) * (ε / (D * D + 1)) < (D * D + 1 : ℝ) * (ε / (D * D + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε hC)
        rwa [mul_div_cancel₀ _ hC.ne'] at h1
      exact (hle1.trans (hle2.trans_eq hsum)).trans_lt hlt
  rw [BorelSpace.measurable_eq (α := DensityMatrix D)]
  refine measurable_generateFrom fun U hU ↦ ?_
  obtain ⟨W, hW_open, hWE⟩ := continuousOn_iff'.mp hcontE U hU
  have hdecomp : (fun φ : SuperOp D ↦ projectiveAction φ ρ) ⁻¹' U =
      ((fun φ : SuperOp D ↦ projectiveAction φ ρ) ⁻¹' U ∩ E) ∪
      ((fun φ : SuperOp D ↦ projectiveAction φ ρ) ⁻¹' U ∩ Eᶜ) := by
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  rw [hdecomp, hWE]
  refine (hW_open.measurableSet.inter hE_meas).union ?_
  have hcompl : (fun φ : SuperOp D ↦ projectiveAction φ ρ) ⁻¹' U ∩ Eᶜ =
      if ρ ∈ U then Eᶜ else ∅ := by
    ext φ
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
    by_cases hφE : φ ∈ E
    · simp only [hφE, not_true_eq_false, and_false, false_iff]
      split_ifs <;> simp [hφE]
    · rw [projectiveAction_eq_self_of_not hφE]
      split_ifs with hρU <;> simp [hφE, hρU]
  rw [hcompl]
  split_ifs
  · exact hE_meas.compl
  · exact MeasurableSet.empty

end Papers.arxiv_2509_08924
