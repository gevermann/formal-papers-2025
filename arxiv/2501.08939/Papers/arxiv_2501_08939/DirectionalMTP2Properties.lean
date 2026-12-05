module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique de Amo, José Juan Quesada-Molina,
   Manuel Úbeda-Flores, "Total positivity and dependence of order statistics", arXiv:2501.08939,
   https://arxiv.org/abs/2501.08939, DOI: https://doi.org/10.3934/math.20231570. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.TotalPositivityClosure
public import Papers.arxiv_2501_08939.DirectionalMTP2Defs

/-!
# Structural Properties of Directional Multivariate Total Positivity (`MTPP₂(α)` and `MTP₂(α)`)

Formalization of Propositions 5–10 of Section 3 of de Amo, Quesada-Molina, and Úbeda-Flores
(2023/2025), *"Total positivity and dependence of order statistics"* (`arXiv:2501.08939`):

- `Papers.«arxiv-2501.08939».dirJointSurvival`: upper-orthant joint survival function
  $\overline{H}(x_0, \dots, x_{d-1}) = \int_{\prod_{i=0}^{d-1} (x_i, \infty)} f(\alpha z)\,dz$
  of the directionally scaled vector $\alpha \mathbf{X}$ (`Total_positivity.tex:190`).
- `Papers.«arxiv-2501.08939».isMTP2Dir_implies_dirJointSurvival_isMTPP2One`,
  `Papers.«arxiv-2501.08939».isMTPP2Dir_implies_dirJointSurvival_isMTPP2One_of_pos`:
  joint survival function of an $\mathrm{MTP}_2(\alpha)$ (or strictly positive
  $\mathrm{MTPP}_2(\alpha)$) density is $\mathrm{MTP}_2(\mathbf{1})$ and
  $\mathrm{MTPP}_2(\mathbf{1})$ (Proposition 5 / `Total_positivity.tex:192-193`).
- `Papers.«arxiv-2501.08939».marginalDrop`, `Papers.«arxiv-2501.08939».marginalSubvec`,
  `Papers.«arxiv-2501.08939».isMTP2Dir_marginalSubvec`,
  `Papers.«arxiv-2501.08939».isMTPP2Dir_marginalSubvec_of_pos`: preservation of directional
  total positivity under coordinate marginalization / subvectors (Proposition 6 /
  `Total_positivity.tex:223-224`).
- `Papers.«arxiv-2501.08939».isMTP2Dir_append_mul`,
  `Papers.«arxiv-2501.08939».isMTPP2Dir_append_mul`: preservation under independent concatenation
  (Proposition 7 / `Total_positivity.tex:267-268`).
- `Papers.«arxiv-2501.08939».isMTP2Dir_pi_prod`,
  `Papers.«arxiv-2501.08939».isMTPP2Dir_pi_prod`: every independent product density is
  $\mathrm{MTP}_2(\alpha)$ and $\mathrm{MTPP}_2(\alpha)$ for every direction $\alpha$
  (Proposition 8 / `Total_positivity.tex:287-288`).
- `Papers.«arxiv-2501.08939».isMTP2Dir_comp_monotone`,
  `Papers.«arxiv-2501.08939».isMTPP2Dir_comp_monotone`,
  `Papers.«arxiv-2501.08939».isMTPP2Dir_dir_orderIso_pullback`: preservation under coordinatewise
  monotone transformations (Proposition 9 / `Total_positivity.tex:290-291`).
- `Papers.«arxiv-2501.08939».isMTP2Dir_kernelMixture`,
  `Papers.«arxiv-2501.08939».isMTPP2Dir_kernelMixture`: conditional-independence mixtures of
  bivariate $\mathrm{MTPP}_2(\alpha_i, 1)$ densities are $\mathrm{MTP}_2(\alpha)$ and
  $\mathrm{MTPP}_2(\alpha)$ (Proposition 10 / `Total_positivity.tex:298-299`).
-/

public section

namespace Papers.arxiv_2501_08939

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Joint Survival Function and Proposition 5 -/

section JointSurvival

variable {d : ℕ}

/-- Joint upper-orthant survival function $\overline{H}(x_0, \dots, x_{d-1}) =
\mathbb{P}[\bigcap_{i=0}^{d-1} (\alpha_i X_i > x_i)] =
\int_{\prod_{i=0}^{d-1} (x_i, \infty)} f(\alpha z)\,dz$ for a joint density
$f : \mathbb{R}^d \to \mathbb{R}$ (`Total_positivity.tex:190,196`). -/
@[expose] noncomputable def dirJointSurvival (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∫ z in Set.pi Set.univ fun i ↦ Set.Ioi (x i), f (dirMul α z)

/-- Definitional expansion of `dirJointSurvival`. -/
theorem dirJointSurvival_def (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    dirJointSurvival α f x =
      ∫ z in Set.pi Set.univ fun i ↦ Set.Ioi (x i), f (dirMul α z) :=
  rfl

/-- **Proposition 5 (`Total_positivity.tex:192-193`, $\mathrm{MTP}_2(\alpha)$ forward)**:
If $f$ is nonnegative, measurable, Lebesgue-integrable, and $\mathrm{MTP}_2(\alpha)$, then the
joint survival function $\overline{H}$ of $\alpha \mathbf{X}$ is $\mathrm{MTP}_2(\mathbf{1})$
and $\mathrm{MTPP}_2(\mathbf{1})$. -/
theorem isMTP2Dir_implies_dirJointSurvival_isMTPP2One {α : Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_mtp2 : IsMTP2Dir α f)
    (hf_int : Integrable (fun z : Fin d → ℝ ↦ f (dirMul α z)) volume) :
    IsMTP2Dir (fun _ : Fin d ↦ (1 : ℝ)) (dirJointSurvival α f) ∧
      IsMTPP2Dir (fun _ : Fin d ↦ (1 : ℝ)) (dirJointSurvival α f) := by
  have hg_meas : Measurable fun z : Fin d → ℝ ↦ f (dirMul α z) :=
    hf_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i))
  have hsurv : IsMultivariateTP2 (dirJointSurvival α f) :=
    IsMultivariateTP2.jointSurvival_pi hg_meas (fun z ↦ hf_nonneg (dirMul α z))
      ((isMTP2Dir_iff_isMultivariateTP2_dirMul α f).mp hf_mtp2) hf_int
  have hmtp2_one : IsMTP2Dir (fun _ : Fin d ↦ (1 : ℝ)) (dirJointSurvival α f) :=
    isMTP2Dir_iff.mpr fun x y ↦ by simpa only [dirMul_one] using hsurv x y
  exact ⟨hmtp2_one, isMTP2Dir_implies_isMTPP2Dir isSignDirection_one hmtp2_one⟩

/-- **Proposition 5 (`Total_positivity.tex:192-193`, strictly positive $\mathrm{MTPP}_2(\alpha)$
forward)**: If $f$ is strictly positive, measurable, Lebesgue-integrable, and
$\mathrm{MTPP}_2(\alpha)$ for a sign direction $\alpha$, then $\overline{H}$ is
$\mathrm{MTPP}_2(\mathbf{1})$. -/
theorem isMTPP2Dir_implies_dirJointSurvival_isMTPP2One_of_pos {α : Fin d → ℝ}
    (hα : IsSignDirection α) {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ z, 0 < f z) (hf_mtpp2 : IsMTPP2Dir α f)
    (hf_int : Integrable (fun z : Fin d → ℝ ↦ f (dirMul α z)) volume) :
    IsMTPP2Dir (fun _ : Fin d ↦ (1 : ℝ)) (dirJointSurvival α f) :=
  (isMTP2Dir_implies_dirJointSurvival_isMTPP2One hf_meas (fun z ↦ (hf_pos z).le)
    ((isMTP2Dir_iff_isMTPP2Dir_of_pos hα hf_pos).mpr hf_mtpp2) hf_int).2

end JointSurvival

/-! ### 2. Marginalization / Subvectors (Proposition 6) -/

section Subvectors

/-- Single-coordinate marginal density obtained by integrating out coordinate
$i \in \mathrm{Fin}(d + 1)$ against Lebesgue measure (`Total_positivity.tex:226`). -/
@[expose] noncomputable def marginalDrop {d : ℕ} (i : Fin (d + 1)) (f : (Fin (d + 1) → ℝ) → ℝ)
    (x' : Fin d → ℝ) : ℝ :=
  ∫ t : ℝ, f (i.insertNth t x')

/-- Definitional expansion of `marginalDrop`. -/
theorem marginalDrop_def {d : ℕ} (i : Fin (d + 1)) (f : (Fin (d + 1) → ℝ) → ℝ)
    (x' : Fin d → ℝ) :
    marginalDrop i f x' = ∫ t : ℝ, f (i.insertNth t x') :=
  rfl

private theorem measurePreserving_neg_volume_real :
    MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := by
  refine ⟨measurable_neg, (Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_).symm⟩
  rw [Measure.map_apply measurable_neg measurableSet_Ioc]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hpre, Real.volume_Ico, Real.volume_Ioc]
  congr 1; ring

/-- Directionally scaled single-coordinate marginal satisfies
`marginalDrop i f (dirMul (Fin.removeNth i α) x') = ∫ t, f (dirMul α (i.insertNth t x'))`
for a sign direction $\alpha$. -/
theorem marginalDrop_dirMul_eq {d : ℕ} (i : Fin (d + 1)) {α : Fin (d + 1) → ℝ}
    (hα : IsSignDirection α) (f : (Fin (d + 1) → ℝ) → ℝ) (x' : Fin d → ℝ) :
    marginalDrop i f (dirMul (Fin.removeNth i α) x') =
      ∫ t : ℝ, f (dirMul α (i.insertNth t x')) := by
  have h1 : ∀ t : ℝ,
      i.insertNth (α i * t) (dirMul (Fin.removeNth i α) x') =
        dirMul α (i.insertNth t x') := by
    intro t; ext k
    refine Fin.succAboveCases i ?_ ?_ k
    · simp
    · intro j; simp [Fin.removeNth_apply]
  have hmul : ∫ t : ℝ, f (i.insertNth (α i * t) (dirMul (Fin.removeNth i α) x')) =
      ∫ t : ℝ, f (i.insertNth t (dirMul (Fin.removeNth i α) x')) := by
    rcases IsSignDirection.eq_one_or_neg_one hα i with hi | hi
    · simp [hi]
    · simp only [hi, neg_one_mul]
      exact measurePreserving_neg_volume_real.integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun t ↦ f (i.insertNth t (dirMul (Fin.removeNth i α) x')))
  calc marginalDrop i f (dirMul (Fin.removeNth i α) x')
      = ∫ t : ℝ, f (i.insertNth t (dirMul (Fin.removeNth i α) x')) := rfl
    _ = ∫ t : ℝ, f (i.insertNth (α i * t) (dirMul (Fin.removeNth i α) x')) := hmul.symm
    _ = ∫ t : ℝ, f (dirMul α (i.insertNth t x')) := by simp_rw [h1]

/-- **Proposition 6 (`Total_positivity.tex:223-224`, single-coordinate step)**: Integrating out
coordinate $i$ of a nonnegative integrable $\mathrm{MTP}_2(\alpha)$ density preserves
$\mathrm{MTP}_2(\alpha^{(i)})$ and $\mathrm{MTPP}_2(\alpha^{(i)})$. -/
theorem isMTP2Dir_marginalDrop {d : ℕ} (i : Fin (d + 1)) {α : Fin (d + 1) → ℝ}
    (hα : IsSignDirection α) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_mtp2 : IsMTP2Dir α f)
    (hf_int : ∀ x' : Fin d → ℝ, Integrable (fun t ↦ f (dirMul α (i.insertNth t x'))) volume) :
    IsMTP2Dir (Fin.removeNth i α) (marginalDrop i f) ∧
      IsMTPP2Dir (Fin.removeNth i α) (marginalDrop i f) := by
  have hg_meas : Measurable fun z : Fin (d + 1) → ℝ ↦ f (dirMul α z) :=
    hf_meas.comp (measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k))
  have hdrop := IsMultivariateTP2.integral_drop i volume hg_meas
    (fun z ↦ hf_nonneg (dirMul α z)) ((isMTP2Dir_iff_isMultivariateTP2_dirMul α f).mp hf_mtp2)
    hf_int
  have hmtp2' : IsMTP2Dir (Fin.removeNth i α) (marginalDrop i f) :=
    isMTP2Dir_iff.mpr fun x' y' ↦ by
      simp only [marginalDrop_dirMul_eq i hα]
      exact hdrop x' y'
  have hα' : IsSignDirection (Fin.removeNth i α) :=
    isSignDirection_iff.mpr fun j ↦ isSignDirection_iff.mp hα (i.succAbove j)
  exact ⟨hmtp2', isMTP2Dir_implies_isMTPP2Dir hα' hmtp2'⟩

/-- **Proposition 6 (`Total_positivity.tex:223-224`, strictly positive single-coordinate step)**:
For a strictly positive integrable $\mathrm{MTPP}_2(\alpha)$ density, integrating out coordinate
$i$ yields an $\mathrm{MTPP}_2(\alpha^{(i)})$ marginal density. -/
theorem isMTPP2Dir_marginalDrop_of_pos {d : ℕ} (i : Fin (d + 1)) {α : Fin (d + 1) → ℝ}
    (hα : IsSignDirection α) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_mtpp2 : IsMTPP2Dir α f)
    (hf_int : ∀ x' : Fin d → ℝ, Integrable (fun t ↦ f (dirMul α (i.insertNth t x'))) volume) :
    IsMTPP2Dir (Fin.removeNth i α) (marginalDrop i f) :=
  (isMTP2Dir_marginalDrop i hα hf_meas (fun x ↦ (hf_pos x).le)
    ((isMTP2Dir_iff_isMTPP2Dir_of_pos hα hf_pos).mpr hf_mtpp2) hf_int).2

/-- Marginal density of a strictly monotone coordinate subvector
$e : \mathrm{Fin}\,k \hookrightarrow_o \mathrm{Fin}\,d$ obtained by integrating out the
complementary coordinates $\{0, \dots, d - 1\} \setminus \mathrm{range}(e)$. -/
@[expose] noncomputable def marginalSubvec {k d : ℕ} (e : Fin k ↪o Fin d) (f : (Fin d → ℝ) → ℝ)
    (y : Fin k → ℝ) : ℝ :=
  ∫ z : {j : Fin d // j ∉ Set.range e} → ℝ,
    f (fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩)

/-- Definitional expansion of `marginalSubvec`. -/
theorem marginalSubvec_def {k d : ℕ} (e : Fin k ↪o Fin d) (f : (Fin d → ℝ) → ℝ)
    (y : Fin k → ℝ) :
    marginalSubvec e f y =
      ∫ z : {j : Fin d // j ∉ Set.range e} → ℝ,
        f (fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩) :=
  rfl

/-- **Proposition 6 (`Total_positivity.tex:223-224`, general subvector)**: If $f$ is nonnegative,
measurable, integrable, and $\mathrm{MTP}_2(\alpha)$, then for any strictly increasing selection
of coordinates $e : \mathrm{Fin}\,k \hookrightarrow_o \mathrm{Fin}\,d$, the marginal density
of $(X_{e(0)}, \dots, X_{e(k-1)})$ is $\mathrm{MTP}_2(\alpha \circ e)$ and
$\mathrm{MTPP}_2(\alpha \circ e)$. -/
theorem isMTP2Dir_marginalSubvec {k d : ℕ} (e : Fin k ↪o Fin d) {α : Fin d → ℝ}
    (hα : IsSignDirection α) {f : (Fin d → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_mtp2 : IsMTP2Dir α f)
    (hf_int : ∀ y : Fin k → ℝ, Integrable
      (fun z : {j : Fin d // j ∉ Set.range e} → ℝ ↦
        f (dirMul α (fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩)))
      volume) :
    IsMTP2Dir (α ∘ e) (marginalSubvec e f) ∧ IsMTPP2Dir (α ∘ e) (marginalSubvec e f) := by
  let C := {j : Fin d // j ∉ Set.range e}
  let eSum : Fin k ⊕ C ≃ Fin d :=
    { toFun := Sum.elim e (fun c ↦ c.1)
      invFun := fun j ↦
        if hj : j ∈ Set.range e then Sum.inl (Classical.choose hj) else Sum.inr ⟨j, hj⟩
      left_inv := by
        rintro (i | ⟨j, hj⟩)
        · have hmem : e i ∈ Set.range e := ⟨i, rfl⟩
          simp only [Sum.elim_inl, hmem, ↓reduceDIte]
          exact congrArg Sum.inl (e.injective (Classical.choose_spec hmem))
        · simp [hj]
      right_inv := by
        intro j
        by_cases hj : j ∈ Set.range e
        · simp only [hj, ↓reduceDIte, Sum.elim_inl]
          exact Classical.choose_spec hj
        · simp [hj] }
  let splitEquiv : (Fin d → ℝ) ≃ᵐ (Fin k → ℝ) × (C → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) eSum).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ C ↦ ℝ))
  let volC : Measure (C → ℝ) := Measure.pi fun _ : C ↦ volume
  have hsymm_eq (y : Fin k → ℝ) (z : C → ℝ) :
      splitEquiv.symm (y, z) =
        fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩ := by
    ext j
    have h0 : splitEquiv.symm (y, z) j =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) eSum)
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ C ↦ ℝ)).symm (y, z)) j := rfl
    rw [h0, MeasurableEquiv.coe_piCongrLeft]
    by_cases hj : j ∈ Set.range e
    · have hj_eq : eSum (Sum.inl (Classical.choose hj)) = j := Classical.choose_spec hj
      conv_lhs => rw [← hj_eq, Equiv.piCongrLeft_apply_apply]
      simp only [hj, ↓reduceDIte]
      rfl
    · have hj_eq : eSum (Sum.inr ⟨j, hj⟩) = j := rfl
      conv_lhs => rw [← hj_eq, Equiv.piCongrLeft_apply_apply]
      simp only [hj, ↓reduceDIte]
      rfl
  have hdir_symm (y : Fin k → ℝ) (z : C → ℝ) :
      splitEquiv.symm (dirMul (α ∘ e) y, z) =
        dirMul α (splitEquiv.symm (y, fun c : C ↦ α c.1 * z c)) := by
    ext j
    rw [hsymm_eq, dirMul_apply, hsymm_eq]
    by_cases hj : j ∈ Set.range e
    · simp only [hj, ↓reduceDIte, dirMul_apply, Function.comp_apply]
      rw [Classical.choose_spec hj]
    · simp [hj, ← mul_assoc, IsSignDirection.mul_self hα j]
  have hmpC_fn : MeasurePreserving (fun (z : C → ℝ) (c : C) ↦ α c.1 * z c) volC volC := by
    refine measurePreserving_pi (fun _ : C ↦ (volume : Measure ℝ))
      (fun _ : C ↦ (volume : Measure ℝ)) (f := fun (c : C) (t : ℝ) ↦ α c.1 * t) fun c ↦ ?_
    by_cases hc : α c.1 = 1
    · have hid : (fun t : ℝ ↦ α c.1 * t) = id := by ext t; simp [hc]
      rw [hid]; exact MeasurePreserving.id volume
    · have hneg : α c.1 = -1 :=
        (IsSignDirection.eq_one_or_neg_one hα c.1).resolve_left hc
      have hfn : (fun t : ℝ ↦ α c.1 * t) = Neg.neg := by ext t; simp [hneg]
      rw [hfn]
      exact measurePreserving_neg_volume_real
  let eC : (C → ℝ) ≃ᵐ (C → ℝ) :=
    { toFun := fun z c ↦ α c.1 * z c
      invFun := fun z c ↦ α c.1 * z c
      left_inv := fun z ↦ by ext c; simp [← mul_assoc, IsSignDirection.mul_self hα c.1]
      right_inv := fun z ↦ by ext c; simp [← mul_assoc, IsSignDirection.mul_self hα c.1]
      measurable_toFun := hmpC_fn.measurable
      measurable_invFun := hmpC_fn.measurable }
  have hmpC : MeasurePreserving eC volC volC := hmpC_fn
  have hmarg_dir (y : Fin k → ℝ) :
      marginalSubvec e f (dirMul (α ∘ e) y) =
        ∫ z : C → ℝ, f (dirMul α (splitEquiv.symm (y, z))) ∂volC := by
    calc marginalSubvec e f (dirMul (α ∘ e) y)
        = ∫ z : C → ℝ, f (splitEquiv.symm (dirMul (α ∘ e) y, z)) ∂volC := by
            dsimp only [marginalSubvec, volC]; rw [← volume_pi]; simp_rw [hsymm_eq]; rfl
      _ = ∫ z : C → ℝ, f (dirMul α (splitEquiv.symm (y, eC z))) ∂volC := by
            simp_rw [hdir_symm]; rfl
      _ = ∫ z : C → ℝ, f (dirMul α (splitEquiv.symm (y, z))) ∂volC :=
            hmpC.integral_comp' fun z ↦ f (dirMul α (splitEquiv.symm (y, z)))
  -- Apply multivariate Ahlswede–Daykin on `volC`
  have hmtp2_sub : IsMTP2Dir (α ∘ e) (marginalSubvec e f) := by
    refine isMTP2Dir_iff.mpr fun y₁ y₂ ↦ ?_
    rw [hmarg_dir y₁, hmarg_dir y₂, hmarg_dir (y₁ ⊔ y₂), hmarg_dir (y₁ ⊓ y₂)]
    let φ : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
    let eφ : (C → ℝ) ≃ᵐ (Fin (Fintype.card C) → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card C) ↦ ℝ) φ
    let volFC : Measure (Fin (Fintype.card C) → ℝ) := Measure.pi fun _ ↦ volume
    have hmpφ : MeasurePreserving eφ volC volFC :=
      measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card C) ↦ volume) φ
    let G : (Fin k → ℝ) → (Fin (Fintype.card C) → ℝ) → ℝ :=
      fun y w ↦ f (dirMul α (splitEquiv.symm (y, eφ.symm w)))
    have hG_meas (y : Fin k → ℝ) : Measurable (G y) := by
      have h1 : Measurable fun w : Fin (Fintype.card C) → ℝ ↦
          splitEquiv.symm (y, eφ.symm w) :=
        splitEquiv.symm.measurable.comp (measurable_const.prodMk eφ.symm.measurable)
      exact hf_meas.comp ((measurable_pi_iff.mpr fun j ↦
        measurable_const.mul (measurable_pi_apply j)).comp h1)
    have hG_nn (y : Fin k → ℝ) (w : Fin (Fintype.card C) → ℝ) : 0 ≤ G y w := hf_nonneg _
    have hG_four : ∀ w₁ w₂ : Fin (Fintype.card C) → ℝ,
        ENNReal.ofReal (G y₁ w₁) * ENNReal.ofReal (G y₂ w₂) ≤
          ENNReal.ofReal (G (y₁ ⊔ y₂) (w₁ ⊔ w₂)) * ENNReal.ofReal (G (y₁ ⊓ y₂) (w₁ ⊓ w₂)) := by
      intro w₁ w₂
      rw [← ENNReal.ofReal_mul (hG_nn y₁ w₁), ← ENNReal.ofReal_mul (hG_nn (y₁ ⊔ y₂) (w₁ ⊔ w₂))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsup : splitEquiv.symm (y₁ ⊔ y₂, eφ.symm (w₁ ⊔ w₂)) =
          splitEquiv.symm (y₁, eφ.symm w₁) ⊔ splitEquiv.symm (y₂, eφ.symm w₂) := by
        ext j; simp only [hsymm_eq, Pi.sup_apply]; split_ifs <;> rfl
      have hinf : splitEquiv.symm (y₁ ⊓ y₂, eφ.symm (w₁ ⊓ w₂)) =
          splitEquiv.symm (y₁, eφ.symm w₁) ⊓ splitEquiv.symm (y₂, eφ.symm w₂) := by
        ext j; simp only [hsymm_eq, Pi.inf_apply]; split_ifs <;> rfl
      dsimp [G]; rw [hsup, hinf]
      exact isMTP2Dir_iff.mp hf_mtp2 _ _
    have had := lintegral_pi_mul_le_of_four_functions
      (fun _ : Fin (Fintype.card C) ↦ (volume : Measure ℝ))
      (hG_meas y₁).ennreal_ofReal (hG_meas y₂).ennreal_ofReal
      (hG_meas (y₁ ⊔ y₂)).ennreal_ofReal (hG_meas (y₁ ⊓ y₂)).ennreal_ofReal hG_four
    have hint_rewrite (y : Fin k → ℝ) :
        ∫ z : C → ℝ, f (dirMul α (splitEquiv.symm (y, z))) ∂volC =
          ∫ w : Fin (Fintype.card C) → ℝ, G y w ∂volFC := by
      rw [← hmpφ.integral_comp' (G y)]
      congr 1 with z
      simp [G]
    have hIntG (y : Fin k → ℝ) : Integrable (G y) volFC := by
      have hC_int : Integrable (fun z : C → ℝ ↦ f (dirMul α (splitEquiv.symm (y, z)))) volC := by
        have heq_fn : (fun z : C → ℝ ↦ f (dirMul α (splitEquiv.symm (y, z)))) =
            fun z : C → ℝ ↦ f (dirMul α (fun j ↦
              if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩)) := by
          ext z; rw [hsymm_eq]
        rw [heq_fn]
        have hvol : volC = (volume : Measure (C → ℝ)) := volume_pi.symm
        rw [hvol]
        exact hf_int y
      have hcomp : (G y) ∘ eφ = fun z : C → ℝ ↦ f (dirMul α (splitEquiv.symm (y, z))) := by
        ext z; simp [G]
      exact (hmpφ.integrable_comp_emb eφ.measurableEmbedding).mp (hcomp ▸ hC_int)
    have heq (y : Fin k → ℝ) :
        ENNReal.ofReal (∫ w, G y w ∂volFC) = ∫⁻ w, ENNReal.ofReal (G y w) ∂volFC :=
      ofReal_integral_eq_lintegral_ofReal (hIntG y) (Filter.Eventually.of_forall (hG_nn y))
    rw [hint_rewrite y₁, hint_rewrite y₂, hint_rewrite (y₁ ⊔ y₂), hint_rewrite (y₁ ⊓ y₂),
      ← ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (a := ∫ w, G (y₁ ⊔ y₂) w ∂volFC) (b := ∫ w, G (y₁ ⊓ y₂) w ∂volFC)
          (integral_nonneg (μ := volFC) fun w ↦ hG_nn (y₁ ⊔ y₂) w)
          (integral_nonneg (μ := volFC) fun w ↦ hG_nn (y₁ ⊓ y₂) w)),
      ENNReal.ofReal_mul (integral_nonneg (μ := volFC) fun w ↦ hG_nn y₁ w),
      ENNReal.ofReal_mul (integral_nonneg (μ := volFC) fun w ↦ hG_nn (y₁ ⊔ y₂) w),
      heq y₁, heq y₂, heq (y₁ ⊔ y₂), heq (y₁ ⊓ y₂)]
    exact had
  have hαe : IsSignDirection (α ∘ e) :=
    isSignDirection_iff.mpr fun i ↦ isSignDirection_iff.mp hα (e i)
  exact ⟨hmtp2_sub, isMTP2Dir_implies_isMTPP2Dir hαe hmtp2_sub⟩

/-- **Proposition 6 (`Total_positivity.tex:223-224`, strictly positive subvector)**: Any subvector
of a strictly positive integrable $\mathrm{MTPP}_2(\alpha)$ random vector is
$\mathrm{MTPP}_2(\alpha \circ e)$. -/
theorem isMTPP2Dir_marginalSubvec_of_pos {k d : ℕ} (e : Fin k ↪o Fin d) {α : Fin d → ℝ}
    (hα : IsSignDirection α) {f : (Fin d → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_mtpp2 : IsMTPP2Dir α f)
    (hf_int : ∀ y : Fin k → ℝ, Integrable
      (fun z : {j : Fin d // j ∉ Set.range e} → ℝ ↦
        f (dirMul α (fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩)))
      volume) :
    IsMTPP2Dir (α ∘ e) (marginalSubvec e f) :=
  (isMTP2Dir_marginalSubvec e hα hf_meas (fun x ↦ (hf_pos x).le)
    ((isMTP2Dir_iff_isMTPP2Dir_of_pos hα hf_pos).mpr hf_mtpp2) hf_int).2

end Subvectors

/-! ### 3. Concatenation, Independence, Monotone Maps, and Kernel Mixtures (Props. 7–10) -/

section FurtherProperties

/-- **Proposition 7 (`Total_positivity.tex:267-268`, $\mathrm{MTP}_2(\alpha, \beta)$)**:
If $f$ is nonnegative $\mathrm{MTP}_2(\alpha)$ and $g$ is nonnegative $\mathrm{MTP}_2(\beta)$,
then their independent concatenation $z \mapsto f(z^{(1)}) g(z^{(2)})$ is
$\mathrm{MTP}_2(\alpha, \beta)$. -/
theorem isMTP2Dir_append_mul {d₁ d₂ : ℕ} {α : Fin d₁ → ℝ} {β : Fin d₂ → ℝ}
    {f : (Fin d₁ → ℝ) → ℝ} {g : (Fin d₂ → ℝ) → ℝ}
    (hf : IsMTP2Dir α f) (hg : IsMTP2Dir β g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) :
    IsMTP2Dir (Fin.append α β) (fun z : Fin (d₁ + d₂) → ℝ ↦
      f (fun i ↦ z (Fin.castAdd d₂ i)) * g (fun j ↦ z (Fin.natAdd d₁ j))) := by
  have h1 : (fun z : Fin (d₁ + d₂) → ℝ ↦
      f (fun i ↦ dirMul (Fin.append α β) z (Fin.castAdd d₂ i)) *
      g (fun j ↦ dirMul (Fin.append α β) z (Fin.natAdd d₁ j))) =
      fun z : Fin (d₁ + d₂) → ℝ ↦
        f (dirMul α (fun i ↦ z (Fin.castAdd d₂ i))) *
        g (dirMul β (fun j ↦ z (Fin.natAdd d₁ j))) := by
    ext z; congr 1
    · congr 1; ext i; simp [dirMul_apply, Fin.append_left]
    · congr 1; ext j; simp [dirMul_apply, Fin.append_right]
  rw [isMTP2Dir_iff_isMultivariateTP2_dirMul, h1]
  exact isMultivariateTP2_append_mul
    ((isMTP2Dir_iff_isMultivariateTP2_dirMul α f).mp hf)
    ((isMTP2Dir_iff_isMultivariateTP2_dirMul β g).mp hg)
    (fun x ↦ hf₀ (dirMul α x)) (fun y ↦ hg₀ (dirMul β y))

/-- **Proposition 7 (`Total_positivity.tex:267-268`, $\mathrm{MTPP}_2(\alpha, \beta)$)**:
If $f$ is nonnegative $\mathrm{MTPP}_2(\alpha)$ and $g$ is nonnegative $\mathrm{MTPP}_2(\beta)$
for sign directions $\alpha, \beta$, then their independent concatenation is
$\mathrm{MTPP}_2(\alpha, \beta)$. -/
theorem isMTPP2Dir_append_mul {d₁ d₂ : ℕ} {α : Fin d₁ → ℝ} {β : Fin d₂ → ℝ}
    (hα : IsSignDirection α) (hβ : IsSignDirection β)
    {f : (Fin d₁ → ℝ) → ℝ} {g : (Fin d₂ → ℝ) → ℝ}
    (hf : IsMTPP2Dir α f) (hg : IsMTPP2Dir β g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) :
    IsMTPP2Dir (Fin.append α β) (fun z : Fin (d₁ + d₂) → ℝ ↦
      f (fun i ↦ z (Fin.castAdd d₂ i)) * g (fun j ↦ z (Fin.natAdd d₁ j))) := by
  have hαβ : IsSignDirection (Fin.append α β) := by
    refine isSignDirection_iff.mpr fun k ↦ Fin.addCases ?_ ?_ k
    · intro i; simp [Fin.append_left, isSignDirection_iff.mp hα i]
    · intro j; simp [Fin.append_right, isSignDirection_iff.mp hβ j]
  have h1 : (fun z : Fin (d₁ + d₂) → ℝ ↦
      f (fun i ↦ dirMul (Fin.append α β) z (Fin.castAdd d₂ i)) *
      g (fun j ↦ dirMul (Fin.append α β) z (Fin.natAdd d₁ j))) =
      fun z : Fin (d₁ + d₂) → ℝ ↦
        f (dirMul α (fun i ↦ z (Fin.castAdd d₂ i))) *
        g (dirMul β (fun j ↦ z (Fin.natAdd d₁ j))) := by
    ext z; congr 1
    · congr 1; ext i; simp [dirMul_apply, Fin.append_left]
    · congr 1; ext j; simp [dirMul_apply, Fin.append_right]
  rw [isMTPP2Dir_iff_isPairwiseTP2_dirMul hαβ, h1]
  exact isPairwiseTP2_append_mul
    ((isMTPP2Dir_iff_isPairwiseTP2_dirMul hα f).mp hf)
    ((isMTPP2Dir_iff_isPairwiseTP2_dirMul hβ g).mp hg)
    (fun x ↦ hf₀ (dirMul α x)) (fun y ↦ hg₀ (dirMul β y))

/-- **Proposition 8 (`Total_positivity.tex:287-288`, $\mathrm{MTP}_2(\alpha)$)**: Every separable
product density $x \mapsto \prod_{i=0}^{d-1} g_i(x_i)$ of independent random variables is
$\mathrm{MTP}_2(\alpha)$ for every direction $\alpha \in \mathbb{R}^d$. -/
theorem isMTP2Dir_pi_prod {d : ℕ} (α : Fin d → ℝ) (g : Fin d → ℝ → ℝ) :
    IsMTP2Dir α (fun x : Fin d → ℝ ↦ ∏ i, g i (x i)) :=
  isMTP2Dir_iff.mpr fun x y ↦ by
    simpa only [dirMul_apply] using isMultivariateTP2_pi_prod (fun i t ↦ g i (α i * t)) x y

/-- **Proposition 8 (`Total_positivity.tex:287-288`, $\mathrm{MTPP}_2(\alpha)$)**: Every separable
product density $x \mapsto \prod_{i=0}^{d-1} g_i(x_i)$ of independent random variables is
$\mathrm{MTPP}_2(\alpha)$ for every sign direction $\alpha$. -/
theorem isMTPP2Dir_pi_prod {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    (g : Fin d → ℝ → ℝ) :
    IsMTPP2Dir α (fun x : Fin d → ℝ ↦ ∏ i, g i (x i)) :=
  isMTP2Dir_implies_isMTPP2Dir hα (isMTP2Dir_pi_prod α g)

/-- **Proposition 9 (`Total_positivity.tex:290-291`, density pullback under order isomorphisms)**:
If $f$ is $\mathrm{MTPP}_2(\alpha)$ for a sign direction $\alpha$ and
$\varphi_0, \dots, \varphi_{d-1} : \mathbb{R} \simeq_o \mathbb{R}$ are monotone bijections, then
the transformed density $g(x) = f(\alpha_0 \varphi_0^{-1}(\alpha_0 x_0), \dots,
\alpha_{d-1} \varphi_{d-1}^{-1}(\alpha_{d-1} x_{d-1}))$ (`Total_positivity.tex:294`) is
$\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTPP2Dir_dir_orderIso_pullback {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {f : (Fin d → ℝ) → ℝ} (hf : IsMTPP2Dir α f) (φ : Fin d → ℝ ≃o ℝ) :
    IsMTPP2Dir α (fun x : Fin d → ℝ ↦ f (fun i ↦ α i * (φ i).symm (α i * x i))) := by
  rw [isMTPP2Dir_iff_isPairwiseTP2_dirMul hα] at hf ⊢
  intro i j hij z u u' v v' hu hv
  have h_eval (a b : ℝ) :
      f (fun k ↦ α k * (φ k).symm
        (α k * dirMul α (Function.update (Function.update z i a) j b) k)) =
      f (dirMul α (Function.update (Function.update (fun k ↦ (φ k).symm (z k)) i ((φ i).symm a))
        j ((φ j).symm b))) := by
    congr 1; ext k
    simp only [dirMul_apply, ← mul_assoc, IsSignDirection.mul_self hα k, one_mul,
      Function.update_apply]
    split_ifs with hk1 hk2
    · subst hk1; rfl
    · subst hk2; rfl
    · rfl
  dsimp only
  rw [h_eval u' v, h_eval u v', h_eval u v, h_eval u' v']
  exact hf i j hij (fun k ↦ (φ k).symm (z k)) ((φ i).symm.monotone hu) ((φ j).symm.monotone hv)

/-- **Proposition 9 (`Total_positivity.tex:290-291`, coordinatewise monotone precomposition)**:
If $H$ is $\mathrm{MTPP}_2(\alpha)$ for a sign direction $\alpha$ and
$\psi_0, \dots, \psi_{d-1} : \mathbb{R} \to \mathbb{R}$ are arbitrary nondecreasing functions
satisfying $\alpha_i \psi_i(\alpha_i t)$ nondecreasing in $t$, then
$x \mapsto H(\psi_0(x_0), \dots, \psi_{d-1}(x_{d-1}))$ is $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTPP2Dir_comp_monotone {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {H : (Fin d → ℝ) → ℝ} (hH : IsMTPP2Dir α H) {ψ : Fin d → ℝ → ℝ}
    (hψ : ∀ i, Monotone fun t ↦ α i * ψ i (α i * t)) :
    IsMTPP2Dir α (fun x : Fin d → ℝ ↦ H (fun i ↦ ψ i (x i))) := by
  rw [isMTPP2Dir_iff_isPairwiseTP2_dirMul hα] at hH ⊢
  intro i j hij z u u' v v' hu hv
  have h_eval (a b : ℝ) :
      H (fun k ↦ ψ k (dirMul α (Function.update (Function.update z i a) j b) k)) =
      H (dirMul α (Function.update
        (Function.update (fun k ↦ α k * ψ k (α k * z k)) i (α i * ψ i (α i * a)))
        j (α j * ψ j (α j * b)))) := by
    congr 1; ext k
    simp only [dirMul_apply, Function.update_apply]
    split_ifs with hk1 hk2
    · subst hk1; simp [← mul_assoc, IsSignDirection.mul_self hα k]
    · subst hk2; simp [← mul_assoc, IsSignDirection.mul_self hα k]
    · simp [← mul_assoc, IsSignDirection.mul_self hα k]
  dsimp only
  rw [h_eval u' v, h_eval u v', h_eval u v, h_eval u' v']
  exact hH i j hij (fun k ↦ α k * ψ k (α k * z k)) (hψ i hu) (hψ j hv)

/-- **Proposition 10 (`Total_positivity.tex:298-299`)**: Let $X_0, \dots, X_{d-1}, Y$ be
conditionally independent given $Y$ with conditional/joint densities $f_i(x_i, y)$ and mixing
measure $\nu$ (e.g., $g(y)\,dy$). If each pair $(X_i, Y)$ is $\mathrm{MTPP}_2(\alpha_i, 1)$
with $|\alpha_i| = 1$, then the marginal density $x \mapsto \int \prod_{i=0}^{d-1} f_i(x_i, y)
\, d\nu(y)$ is both $\mathrm{MTP}_2(\alpha)$ and $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTP2Dir_kernelMixture {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {f : Fin d → ℝ → ℝ → ℝ}
    (hf_nonneg : ∀ i u y, 0 ≤ f i u y)
    (hf_meas : ∀ i, Measurable (Function.uncurry (f i)))
    (hf_pair : ∀ i, IsMTPP2Dir ![α i, 1] (fun p : Fin 2 → ℝ ↦ f i (p 0) (p 1)))
    (ν : Measure ℝ) [SigmaFinite ν]
    (hf_int : ∀ x : Fin d → ℝ, Integrable (fun y ↦ ∏ i, f i (x i) y) ν) :
    IsMTP2Dir α (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, f i (x i) y) ∂ν) ∧
      IsMTPP2Dir α (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, f i (x i) y) ∂ν) := by
  let q : Fin d → ℝ → ℝ → ℝ := fun i u y ↦ f i (α i * u) y
  have hq_nonneg : ∀ i u y, 0 ≤ q i u y := fun i u y ↦ hf_nonneg i (α i * u) y
  have hq_meas : ∀ i, Measurable (Function.uncurry (q i)) := fun i ↦
    (hf_meas i).comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hq_tp2 : ∀ i, IsTotallyPositiveTwo (q i) := by
    intro i x x' hx y y' hy
    have hαi : IsSignDirection (![α i, 1] : Fin 2 → ℝ) := by
      refine isSignDirection_iff.mpr fun k ↦ ?_; fin_cases k
      · exact isSignDirection_iff.mp hα i
      · exact abs_one
    have hpw := (isMTPP2Dir_iff_isPairwiseTP2_dirMul hαi _).mp (hf_pair i)
      0 1 (by decide) ![x, y] hx hy
    simpa [q, dirMul_apply, Function.update_apply, mul_comm] using hpw
  have hq_int : ∀ x : Fin d → ℝ, Integrable (fun y ↦ ∏ i, q i (x i) y) ν :=
    fun x ↦ hf_int (dirMul α x)
  have hmtp2 : IsMTP2Dir α (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, f i (x i) y) ∂ν) :=
    (isMTP2Dir_iff_isMultivariateTP2_dirMul α
      (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, f i (x i) y) ∂ν)).mpr
      (IsMultivariateTP2.kernelMixture hq_nonneg hq_meas hq_tp2 ν hq_int)
  exact ⟨hmtp2, isMTP2Dir_implies_isMTPP2Dir hα hmtp2⟩

/-- **Proposition 10 (`Total_positivity.tex:298-299`, $\mathrm{MTPP}_2(\alpha)$ conclusion)**:
Under conditional independence given $Y$, pairwise directional positivity
$\mathrm{MTPP}_2(\alpha_i, 1)$ for all $i$ implies $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTPP2Dir_kernelMixture {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {f : Fin d → ℝ → ℝ → ℝ}
    (hf_nonneg : ∀ i u y, 0 ≤ f i u y)
    (hf_meas : ∀ i, Measurable (Function.uncurry (f i)))
    (hf_pair : ∀ i, IsMTPP2Dir ![α i, 1] (fun p : Fin 2 → ℝ ↦ f i (p 0) (p 1)))
    (ν : Measure ℝ) [SigmaFinite ν]
    (hf_int : ∀ x : Fin d → ℝ, Integrable (fun y ↦ ∏ i, f i (x i) y) ν) :
    IsMTPP2Dir α (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, f i (x i) y) ∂ν) :=
  (isMTP2Dir_kernelMixture hα hf_nonneg hf_meas hf_pair ν hf_int).2

end FurtherProperties

end Papers.arxiv_2501_08939
