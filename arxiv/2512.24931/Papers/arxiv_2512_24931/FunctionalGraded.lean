module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siye Wu, Haoran Yang, "On a new filtration
   of the variational bicomplex", arXiv:2512.24931, https://arxiv.org/abs/2512.24931. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24931.Filtration
import Mathlib.Algebra.BigOperators.Fin

/-!
# Filtration on Functional Forms and Associated Graded Modules

Formalization of Section 4 of Siye Wu and Haoran Yang, *On a new filtration of the variational
bicomplex* (`arXiv:2512.24931v1`, `filt.tex:442–575`), establishing:

- Basic monotonicity and exhaustiveness of the induced filtration `filtFunctionalForms`
  ($F^l \mathcal{F}^s$) on functional $s$-forms ($s \ge 1$).
- Lemma `lem:GrF`: natural $\mathbb{R}$-linear embedding `grFunctionalFormsToGrTopVertFormZero`
  of $\mathrm{Gr}^l \mathcal{F}^s$ into $\mathrm{Gr}^l \Omega^{m,s}_0$.
- Lemma `lem:FI`: identification `filtFunctionalForms_eq_map_interiorEuler` showing
  $F^l \mathcal{F}^s = I(F^l \Omega^{m,s}_0)$ for $1 \le s$.
- Block-matrix decomposition of $I_l$ under $F^l \Omega^{m,s}_0 \cong F^{l-1}\Omega^{m,s}_0 \times
  \mathrm{Gr}^l \Omega^{m,s}_0$, the off-diagonal block $B_l$, the graph $\Gamma_l$, and
  $F^l \mathcal{F}^s = F^{l-1} \mathcal{F}^s \oplus \Gamma_l$.
- Theorem `thm:GrF`: natural $\mathbb{R}$-linear isomorphism $\mathrm{Gr}^l \mathcal{F}^s \cong
  \bar{I}_l(\mathrm{Gr}^l \Omega^{m,s}_0)$ onto an $\mathcal{R}^\infty$-submodule of
  $\mathrm{Gr}^l \Omega^{m,s}_0$.
- Corollary `cor:GrF`: finite direct-sum decomposition
  $F^l \mathcal{F}^s = \bigoplus_{k=0}^l \Gamma_k$ and uniqueness of graded components.
-/

public section

namespace Papers.arxiv_2512_24931

open Manifold

/-! ### 1. Basic filtration properties on $\mathcal{F}^s$ -/

section FunctionalFiltration

theorem filtFunctionalForms_le_functionalForms (m q s l : ℕ) :
    filtFunctionalForms m q s l ≤ functionalForms m q s := by
  rw [filtFunctionalForms_def]
  exact inf_le_left

theorem filtFunctionalForms_le_filtTopVertFormZero (m q s l : ℕ) :
    filtFunctionalForms m q s l ≤ (filtTopVertFormZero m q s l).restrictScalars ℝ := by
  rw [filtFunctionalForms_def]
  exact inf_le_right

theorem filtFunctionalForms_mono (m q s : ℕ) : Monotone (filtFunctionalForms m q s) := by
  intro l₁ l₂ h
  rw [filtFunctionalForms_def, filtFunctionalForms_def]
  exact inf_le_inf_left _ (filtTopVertFormZero_mono m q s h)

theorem exists_mem_filtFunctionalForms {m q s : ℕ} (hs : 1 ≤ s) {ω : TopVertForm m q s}
    (hω : ω ∈ functionalForms m q s) : ∃ l : ℕ, ω ∈ filtFunctionalForms m q s l :=
  let ⟨l, hl⟩ := exists_mem_filtTopVertFormZero (functionalForms_le_topVertFormZero m q s hs hω)
  ⟨l, mem_filtFunctionalForms.mpr ⟨hω, hl⟩⟩

theorem filtFunctionalForms_exhaustive (m q s : ℕ) (hs : 1 ≤ s) :
    (⨆ l : ℕ, filtFunctionalForms m q s l) = functionalForms m q s :=
  le_antisymm (iSup_le fun _ ↦ filtFunctionalForms_le_functionalForms m q s _) fun _ hω ↦
    let ⟨l, hl⟩ := exists_mem_filtFunctionalForms hs hω
    Submodule.mem_iSup_of_mem l hl

theorem exists_filtFunctionalForms_not_smul_closed {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    ∃ (f : JetSmoothRing m q) (ω : TopVertForm m q 2),
      ω ∈ filtFunctionalForms m q 2 3 ∧
      f • ω ∉ filtFunctionalForms m q 2 3 := by
  obtain ⟨f, ω, hω, _, hnot⟩ := exists_interiorEuler_not_ringLinear hm hq
  refine ⟨f, interiorEuler m q 2 ω, mem_filtFunctionalForms.mpr
    ⟨(mem_functionalForms_iff (by omega) _).mpr (interiorEuler_idem (by omega) ω),
      prop_IbarI_part1 hω⟩, fun hmem ↦ hnot (mem_filtFunctionalForms.mp hmem).1⟩

end FunctionalFiltration

/-! ### 2. Lemma `lem:GrF`:
Embedding $\mathrm{Gr}^l \mathcal{F}^s \hookrightarrow \mathrm{Gr}^l \Omega^{m,s}_0$ -/

section LemmaGrF

private noncomputable def filtFunctionalToZeroIncl (m q s l : ℕ) :
    filtFunctionalForms m q s l →ₗ[ℝ] filtTopVertFormZero m q s l where
  toFun ω := ⟨ω.1, (mem_filtFunctionalForms.mp ω.2).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Natural $\mathbb{R}$-linear map $\mathrm{Gr}^l \mathcal{F}^s \to \mathrm{Gr}^l \Omega^{m,s}_0$
sending $\omega + F^{l-1}\mathcal{F}^s \mapsto \omega + F^{l-1}\Omega^{m,s}_0$ (`lem:GrF`). -/
noncomputable def grFunctionalFormsToGrTopVertFormZero (m q s l : ℕ) :
    GrFunctionalForms m q s l →ₗ[ℝ] GrTopVertFormZero m q s l :=
  Submodule.liftQ _
    (((Submodule.mkQ _).restrictScalars ℝ).comp (filtFunctionalToZeroIncl m q s l))
    fun ω hω ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply]
      exact (mem_prevFiltFunctionalForms.mp hω).2

theorem grFunctionalFormsToGrTopVertFormZero_mk (m q s l : ℕ)
    (ω : filtFunctionalForms m q s l) :
    grFunctionalFormsToGrTopVertFormZero m q s l (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk ⟨ω.1, (mem_filtFunctionalForms.mp ω.2).2⟩ := by
  simp only [grFunctionalFormsToGrTopVertFormZero, Submodule.liftQ_apply, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, Submodule.mkQ_apply]
  rfl

/-- Lemma `lem:GrF` (`filt.tex:458–482`): the natural map
$\mathrm{Gr}^l \mathcal{F}^s \to \mathrm{Gr}^l \Omega^{m,s}_0$ is injective. -/
theorem grFunctionalFormsToGrTopVertFormZero_injective (m q s l : ℕ) :
    Function.Injective (grFunctionalFormsToGrTopVertFormZero m q s l) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H ω =>
    rw [grFunctionalFormsToGrTopVertFormZero_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply] at hx
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    exact mem_prevFiltFunctionalForms.mpr ⟨(mem_filtFunctionalForms.mp ω.2).1, hx⟩

/-- Alias for `grFunctionalFormsToGrTopVertFormZero_injective` matching `lem:GrF`. -/
theorem lem_GrF (m q s l : ℕ) :
    Function.Injective (grFunctionalFormsToGrTopVertFormZero m q s l) :=
  grFunctionalFormsToGrTopVertFormZero_injective m q s l

end LemmaGrF

/-! ### 3. Lemma `lem:FI`: $F^l \mathcal{F}^s = I(F^l \Omega^{m,s}_0)$ -/

section LemmaFI

/-- Lemma `lem:FI` (`filt.tex:484–494`): for $1 \le s$ and all $l \ge 0$,
$F^l \mathcal{F}^s = I(F^l \Omega^{m,s}_0)$. -/
theorem filtFunctionalForms_eq_map_interiorEuler (m q s l : ℕ) (hs : 1 ≤ s) :
    filtFunctionalForms m q s l =
      Submodule.map (interiorEuler m q s) ((filtTopVertFormZero m q s l).restrictScalars ℝ) := by
  refine le_antisymm ?_ ?_
  · intro ω hω
    rw [mem_filtFunctionalForms] at hω
    exact ⟨ω, hω.2, (mem_functionalForms_iff hs ω).mp hω.1⟩
  · rintro _ ⟨η, hη, rfl⟩
    exact mem_filtFunctionalForms.mpr
      ⟨(mem_functionalForms_iff hs _).mpr (interiorEuler_idem hs η), prop_IbarI_part1 hη⟩

/-- Alias for `filtFunctionalForms_eq_map_interiorEuler` matching `lem:FI`. -/
theorem lem_FI (m q s l : ℕ) (hs : 1 ≤ s) :
    filtFunctionalForms m q s l =
      Submodule.map (interiorEuler m q s) ((filtTopVertFormZero m q s l).restrictScalars ℝ) :=
  filtFunctionalForms_eq_map_interiorEuler m q s l hs

theorem mem_filtFunctionalForms_iff_exists_interiorEuler {m q s l : ℕ} (hs : 1 ≤ s)
    {ω : TopVertForm m q s} :
    ω ∈ filtFunctionalForms m q s l ↔
      ∃ η ∈ filtTopVertFormZero m q s l, interiorEuler m q s η = ω := by
  rw [filtFunctionalForms_eq_map_interiorEuler m q s l hs, Submodule.mem_map]
  rfl

theorem prevFiltFunctionalForms_eq_map_interiorEuler (m q s l : ℕ) (hs : 1 ≤ s) :
    prevFiltFunctionalForms m q s l =
      Submodule.map (interiorEuler m q s) ((prevFiltTopVertFormZero m q s l).restrictScalars ℝ)
        := by
  cases l with
  | zero => simp
  | succ k =>
    rw [prevFiltFunctionalForms_succ, prevFiltTopVertFormZero_succ]
    exact filtFunctionalForms_eq_map_interiorEuler m q s k hs

end LemmaFI

/-! ### 4. Block-matrix form of $I_l$, operator $B_l$, and graph $\Gamma_l$ -/

section BlockMatrixAndGraph

theorem interiorEuler_mem_prevFiltTopVertFormZero {m q s l : ℕ} {ω : TopVertForm m q s}
    (hω : ω ∈ prevFiltTopVertFormZero m q s l) :
    interiorEuler m q s ω ∈ prevFiltTopVertFormZero m q s l := by
  cases l with
  | zero =>
    rw [prevFiltTopVertFormZero_zero, Submodule.mem_bot] at hω ⊢
    rw [hω, map_zero]
  | succ k =>
    rw [prevFiltTopVertFormZero_succ] at hω ⊢
    exact prop_IbarI_part1 hω

/-- Restriction $I_l : F^l \Omega^{m,s}_0 \to F^l \Omega^{m,s}_0$ of the interior Euler operator. -/
noncomputable def interiorEulerFilt (m q s l : ℕ) :
    filtTopVertFormZero m q s l →ₗ[ℝ] filtTopVertFormZero m q s l where
  toFun ω := ⟨interiorEuler m q s ω.1, prop_IbarI_part1 ω.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

@[simp] theorem coe_interiorEulerFilt (m q s l : ℕ) (ω : filtTopVertFormZero m q s l) :
    (interiorEulerFilt m q s l ω : TopVertForm m q s) = interiorEuler m q s ω.1 := by
  rfl

theorem interiorEulerFilt_idem {m q s l : ℕ} (hs : 1 ≤ s) (ω : filtTopVertFormZero m q s l) :
    interiorEulerFilt m q s l (interiorEulerFilt m q s l ω) = interiorEulerFilt m q s l ω :=
  Subtype.ext (interiorEuler_idem hs ω.1)

/-- Restriction $I_{l-1} : F^{l-1} \Omega^{m,s}_0 \to F^{l-1} \Omega^{m,s}_0$ of $I$. -/
noncomputable def interiorEulerPrevFilt (m q s l : ℕ) :
    prevFiltTopVertFormZero m q s l →ₗ[ℝ] prevFiltTopVertFormZero m q s l where
  toFun ω := ⟨interiorEuler m q s ω.1, interiorEuler_mem_prevFiltTopVertFormZero ω.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

@[simp] theorem coe_interiorEulerPrevFilt (m q s l : ℕ) (ω : prevFiltTopVertFormZero m q s l) :
    (interiorEulerPrevFilt m q s l ω : TopVertForm m q s) = interiorEuler m q s ω.1 := by
  rfl

theorem interiorEulerPrevFilt_idem {m q s l : ℕ} (hs : 1 ≤ s)
    (ω : prevFiltTopVertFormZero m q s l) :
    interiorEulerPrevFilt m q s l (interiorEulerPrevFilt m q s l ω) =
      interiorEulerPrevFilt m q s l ω :=
  Subtype.ext (interiorEuler_idem hs ω.1)

/-- Off-diagonal block $B_l : \mathrm{Gr}^l \Omega^{m,s}_0 \to F^{l-1}\Omega^{m,s}_0$ of $I_l$
under the $\mathcal{R}^\infty$-module splitting
$F^l \Omega^{m,s}_0 \cong F^{l-1} \Omega^{m,s}_0 \times \mathrm{Gr}^l \Omega^{m,s}_0$. -/
noncomputable def offDiagBlock (m q s l : ℕ) :
    GrTopVertFormZero m q s l →ₗ[ℝ] prevFiltTopVertFormZero m q s l :=
  (LinearMap.fst ℝ (prevFiltTopVertFormZero m q s l) (GrTopVertFormZero m q s l)).comp
    (((filtTopVertFormZeroSplitGrEquiv m q s l).toLinearMap.restrictScalars ℝ).comp
      ((interiorEulerFilt m q s l).comp
        (((filtTopVertFormZeroSplitGrEquiv m q s l).symm.toLinearMap.restrictScalars ℝ).comp
          (LinearMap.inr ℝ (prevFiltTopVertFormZero m q s l) (GrTopVertFormZero m q s l)))))

@[simp] theorem offDiagBlock_apply (m q s l : ℕ) (η : GrTopVertFormZero m q s l) :
    offDiagBlock m q s l η = (filtTopVertFormZeroSplitGrEquiv m q s l
      (interiorEulerFilt m q s l ((filtTopVertFormZeroSplitGrEquiv m q s l).symm (0, η)))).1 := by
  rfl

/-- Block-matrix form $I_l(\omega, \eta) = (I_{l-1}\omega + B_l \eta, \bar{I}_l \eta)$
(`filt.tex:510–517`). -/
theorem interiorEulerFilt_block_form (m q s l : ℕ)
    (ω : prevFiltTopVertFormZero m q s l) (η : GrTopVertFormZero m q s l) :
    filtTopVertFormZeroSplitGrEquiv m q s l
        (interiorEulerFilt m q s l ((filtTopVertFormZeroSplitGrEquiv m q s l).symm (ω, η))) =
      (interiorEulerPrevFilt m q s l ω +
        offDiagBlock m q s l η, gradedInteriorEuler m q s l η) := by
  have hsplit : (ω, η) = (ω, 0) + (0, η) := Prod.ext (add_zero ω).symm (zero_add η).symm
  rw [hsplit, map_add, map_add, map_add]
  have hω : filtTopVertFormZeroSplitGrEquiv m q s l
      (interiorEulerFilt m q s l ((filtTopVertFormZeroSplitGrEquiv m q s l).symm (ω, 0))) =
      (interiorEulerPrevFilt m q s l ω, 0) := by
    rw [filtTopVertFormZeroSplitGrEquiv_symm_zero]
    have hI : interiorEulerFilt m q s l
        ⟨ω.1, prevFiltTopVertFormZero_le_filtTopVertFormZero m q s l ω.2⟩ =
        (filtTopVertFormZeroSplitGrEquiv m q s l).symm (interiorEulerPrevFilt m q s l ω, 0) := by
      rw [filtTopVertFormZeroSplitGrEquiv_symm_zero]
      exact Subtype.ext (coe_interiorEulerFilt m q s l _)
    rw [hI, LinearEquiv.apply_symm_apply]
  have hη_snd : (filtTopVertFormZeroSplitGrEquiv m q s l
      (interiorEulerFilt m q s l
        ((filtTopVertFormZeroSplitGrEquiv m q s l).symm (0, η)))).2 =
      gradedInteriorEuler m q s l η := by
    let z := (filtTopVertFormZeroSplitGrEquiv m q s l).symm (0, η)
    change (filtTopVertFormZeroSplitGrEquiv m q s l (interiorEulerFilt m q s l z)).2 =
      gradedInteriorEuler m q s l η
    have hz : Submodule.Quotient.mk z = η := by
      simpa [z] using (filtTopVertFormZeroSplitGrEquiv_snd m q s l z).symm
    rw [filtTopVertFormZeroSplitGrEquiv_snd, ← hz, gradedInteriorEuler_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (coe_interiorEulerFilt m q s l z))
  rw [hω]
  ext1
  · simp [offDiagBlock_apply]
  · simp [hη_snd]

/-- Identity $I_{l-1} B_l + B_l \bar{I}_l = B_l$ deduced from $I_l^2 = I_l$ (`filt.tex:519`). -/
theorem offDiagBlock_idem_eq (m q s l : ℕ) (hs : 1 ≤ s) (η : GrTopVertFormZero m q s l) :
    interiorEulerPrevFilt m q s l (offDiagBlock m q s l η) +
      offDiagBlock m q s l (gradedInteriorEuler m q s l η) = offDiagBlock m q s l η := by
  let u := (filtTopVertFormZeroSplitGrEquiv m q s l).symm (0, η)
  have hu_idem : interiorEulerFilt m q s l (interiorEulerFilt m q s l u) =
      interiorEulerFilt m q s l u := interiorEulerFilt_idem hs u
  have h1 := congrArg (fun x ↦ (filtTopVertFormZeroSplitGrEquiv m q s l x).1) hu_idem
  have hblk0 : filtTopVertFormZeroSplitGrEquiv m q s l (interiorEulerFilt m q s l u) =
      (offDiagBlock m q s l η, gradedInteriorEuler m q s l η) := by
    simpa [u] using interiorEulerFilt_block_form m q s l 0 η
  have hIu : interiorEulerFilt m q s l u =
      (filtTopVertFormZeroSplitGrEquiv m q s l).symm
        (offDiagBlock m q s l η, gradedInteriorEuler m q s l η) := by
    rw [← hblk0, LinearEquiv.symm_apply_apply]
  rw [hIu, interiorEulerFilt_block_form] at h1
  simpa [u] using h1

private theorem offDiagBlock_idem_eq_all (m q s l : ℕ) (η : GrTopVertFormZero m q s l) :
    interiorEulerPrevFilt m q s l (offDiagBlock m q s l η) +
      offDiagBlock m q s l (gradedInteriorEuler m q s l η) = offDiagBlock m q s l η := by
  by_cases hs : 1 ≤ s
  · exact offDiagBlock_idem_eq m q s l hs η
  · obtain rfl : s = 0 := by omega
    have h0 : ∀ x : prevFiltTopVertFormZero m q 0 l, interiorEulerPrevFilt m q 0 l x = 0 :=
      fun x ↦ Subtype.ext (by simp)
    have hB : ∀ x : GrTopVertFormZero m q 0 l, offDiagBlock m q 0 l x = 0 := fun x ↦ by
      rw [offDiagBlock_apply]
      have hz : interiorEulerFilt m q 0 l
          ((filtTopVertFormZeroSplitGrEquiv m q 0 l).symm (0, x)) = 0 :=
        Subtype.ext (by simp)
      rw [hz, LinearEquiv.map_zero, Prod.fst_zero]
    rw [h0, hB, hB, add_zero]

/-- Identity $B_l (\mathrm{id} - \bar{I}_l) = I_{l-1} B_l$ (`filt.tex:521`). -/
theorem offDiagBlock_sub_graded (m q s l : ℕ) (η : GrTopVertFormZero m q s l) :
    offDiagBlock m q s l (η - gradedInteriorEuler m q s l η) =
      interiorEulerPrevFilt m q s l (offDiagBlock m q s l η) := by
  rw [map_sub]
  exact sub_eq_of_eq_add (offDiagBlock_idem_eq_all m q s l η).symm

/-- Identity $B_l \bar{I}_l = (\mathrm{id} - I_{l-1}) B_l$ (`filt.tex:522`). -/
theorem offDiagBlock_graded (m q s l : ℕ) (η : GrTopVertFormZero m q s l) :
    offDiagBlock m q s l (gradedInteriorEuler m q s l η) =
      offDiagBlock m q s l η - interiorEulerPrevFilt m q s l (offDiagBlock m q s l η) :=
  eq_sub_of_add_eq' (offDiagBlock_idem_eq_all m q s l η)

theorem offDiagBlock_mem_range_of_mem_sub {m q s l : ℕ} {η : GrTopVertFormZero m q s l}
    (hη : η ∈ LinearMap.range (LinearMap.id - gradedInteriorEuler m q s l)) :
    offDiagBlock m q s l η ∈ LinearMap.range (interiorEulerPrevFilt m q s l) := by
  rcases hη with ⟨ξ, rfl⟩
  exact ⟨offDiagBlock m q s l ξ, (offDiagBlock_sub_graded m q s l ξ).symm⟩

theorem offDiagBlock_mem_range_sub_of_mem {m q s l : ℕ} (hs : 1 ≤ s)
    {η : GrTopVertFormZero m q s l} (hη : η ∈ LinearMap.range (gradedInteriorEuler m q s l)) :
    offDiagBlock m q s l η ∈ LinearMap.range (LinearMap.id - interiorEulerPrevFilt m q s l) := by
  rcases hη with ⟨ξ, rfl⟩
  refine ⟨offDiagBlock m q s l (gradedInteriorEuler m q s l ξ), ?_⟩
  have h1 := offDiagBlock_graded m q s l (gradedInteriorEuler m q s l ξ)
  rw [gradedInteriorEuler_idem hs ξ] at h1
  exact h1.symm

theorem range_sub_gradedInteriorEuler_eq_ker (m q s l : ℕ) (hs : 1 ≤ s) :
    LinearMap.range (LinearMap.id - gradedInteriorEuler m q s l) =
      LinearMap.ker (gradedInteriorEuler m q s l) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
  refine ⟨?_, fun hx ↦ ⟨x, by rw [hx, sub_zero]⟩⟩
  rintro ⟨y, rfl⟩
  rw [map_sub, gradedInteriorEuler_idem hs y, sub_self]

/-- $\mathcal{R}^\infty$-module direct-sum decomposition
$\mathrm{Gr}^l \Omega^{m,s}_0 = \mathrm{im}(\mathrm{id} - \bar{I}_l) \oplus \mathrm{im}(\bar{I}_l)$
(`filt.tex:526`). -/
theorem isCompl_ker_gradedInteriorEuler_range (m q s l : ℕ) (hs : 1 ≤ s) :
    IsCompl (LinearMap.range (LinearMap.id - gradedInteriorEuler m q s l))
      (LinearMap.range (gradedInteriorEuler m q s l)) := by
  rw [range_sub_gradedInteriorEuler_eq_ker m q s l hs]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxker, y, rfl⟩
    exact (gradedInteriorEuler_idem hs y).symm.trans (LinearMap.mem_ker.mp hxker)
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    have hsplit : x = (x - gradedInteriorEuler m q s l x) + gradedInteriorEuler m q s l x :=
      (sub_add_cancel x _).symm
    rw [hsplit]
    exact Submodule.add_mem_sup
      (by simp [gradedInteriorEuler_idem hs x]) ⟨x, rfl⟩

/-- The graph embedding $\eta \mapsto (B_l \eta, \eta)$ from $\mathrm{im}(\bar{I}_l)$ into
`TopVertForm m q s` (`filt.tex:533–535`). -/
noncomputable def graphLift (m q s l : ℕ) :
    LinearMap.range (gradedInteriorEuler m q s l) →ₗ[ℝ] TopVertForm m q s :=
  ((filtTopVertFormZero m q s l).subtype.restrictScalars ℝ).comp
    (((filtTopVertFormZeroSplitGrEquiv m q s l).symm.toLinearMap.restrictScalars ℝ).comp
      (((offDiagBlock m q s l).prod LinearMap.id).comp
        ((LinearMap.range (gradedInteriorEuler m q s l)).subtype.restrictScalars ℝ)))

@[simp] theorem graphLift_apply (m q s l : ℕ)
    (η : LinearMap.range (gradedInteriorEuler m q s l)) :
    graphLift m q s l η =
      ((filtTopVertFormZeroSplitGrEquiv m q s l).symm (offDiagBlock m q s l η.1, η.1)).1 := by
  rfl

theorem graphLift_mem_filtTopVertFormZero (m q s l : ℕ)
    (η : LinearMap.range (gradedInteriorEuler m q s l)) :
    graphLift m q s l η ∈ filtTopVertFormZero m q s l :=
  ((filtTopVertFormZeroSplitGrEquiv m q s l).symm (offDiagBlock m q s l η.1, η.1)).2

theorem graphLift_injective (m q s l : ℕ) : Function.Injective (graphLift m q s l) := by
  intro η₁ η₂ h
  have hsub : (filtTopVertFormZeroSplitGrEquiv m q s l).symm (offDiagBlock m q s l η₁.1, η₁.1) =
      (filtTopVertFormZeroSplitGrEquiv m q s l).symm (offDiagBlock m q s l η₂.1, η₂.1) :=
    Subtype.ext h
  have hp := (filtTopVertFormZeroSplitGrEquiv m q s l).symm.injective hsub
  exact Subtype.ext (congrArg Prod.snd hp)

/-- The graph subspace $\Gamma_l = \{(B_l \eta, \eta) : \eta \in \mathrm{im}(\bar{I}_l)\}$ inside
`TopVertForm m q s` (`filt.tex:534`). -/
noncomputable def graphSubspace (m q s l : ℕ) : Submodule ℝ (TopVertForm m q s) :=
  LinearMap.range (graphLift m q s l)

theorem graphLift_mem_graphSubspace (m q s l : ℕ)
    (η : LinearMap.range (gradedInteriorEuler m q s l)) :
    graphLift m q s l η ∈ graphSubspace m q s l :=
  ⟨η, rfl⟩

@[simp] theorem mem_graphSubspace {m q s l : ℕ} {ω : TopVertForm m q s} :
    ω ∈ graphSubspace m q s l ↔
      ∃ η : LinearMap.range (gradedInteriorEuler m q s l), graphLift m q s l η = ω := by
  rfl

theorem interiorEuler_graphLift {m q s l : ℕ} (hs : 1 ≤ s)
    (η : LinearMap.range (gradedInteriorEuler m q s l)) :
    interiorEuler m q s (graphLift m q s l η) = graphLift m q s l η := by
  let z : filtTopVertFormZero m q s l :=
    (filtTopVertFormZeroSplitGrEquiv m q s l).symm (offDiagBlock m q s l η.1, η.1)
  have hfix : gradedInteriorEuler m q s l η.1 = η.1 := by
    obtain ⟨ξ, hξ⟩ := η.2
    rw [← hξ, gradedInteriorEuler_idem hs ξ]
  have hz : interiorEulerFilt m q s l z = z := by
    apply (filtTopVertFormZeroSplitGrEquiv m q s l).injective
    rw [interiorEulerFilt_block_form, LinearEquiv.apply_symm_apply]
    ext1
    · have hsum := offDiagBlock_idem_eq m q s l hs η.1
      rw [hfix] at hsum
      exact hsum
    · exact hfix
  exact congrArg Subtype.val hz

theorem graphSubspace_le_filtFunctionalForms (m q s l : ℕ) (hs : 1 ≤ s) :
    graphSubspace m q s l ≤ filtFunctionalForms m q s l := by
  rintro _ ⟨η, rfl⟩
  exact mem_filtFunctionalForms.mpr
    ⟨(mem_functionalForms_iff hs _).mpr (interiorEuler_graphLift hs η),
      graphLift_mem_filtTopVertFormZero m q s l η⟩

theorem disjoint_prevFiltFunctionalForms_graphSubspace (m q s l : ℕ) :
    Disjoint (prevFiltFunctionalForms m q s l) (graphSubspace m q s l) := by
  rw [Submodule.disjoint_def]
  rintro ω hprev ⟨η, hη⟩
  have hω0 : ω ∈ prevFiltTopVertFormZero m q s l := (mem_prevFiltFunctionalForms.mp hprev).2
  have heq : (filtTopVertFormZeroSplitGrEquiv m q s l).symm (offDiagBlock m q s l η.1, η.1) =
      (filtTopVertFormZeroSplitGrEquiv m q s l).symm (⟨ω, hω0⟩, 0) := by
    rw [filtTopVertFormZeroSplitGrEquiv_symm_zero]
    exact Subtype.ext hη
  have hη0 : η.1 = 0 :=
    congrArg Prod.snd ((filtTopVertFormZeroSplitGrEquiv m q s l).symm.injective heq)
  have hη' : η = 0 := Subtype.ext hη0
  rw [← hη, hη', map_zero]

/-- Direct-sum decomposition $F^l \mathcal{F}^s = F^{l-1}\mathcal{F}^s \oplus \Gamma_l$
(`filt.tex:539`). -/
theorem sup_prevFiltFunctionalForms_graphSubspace (m q s l : ℕ) (hs : 1 ≤ s) :
    prevFiltFunctionalForms m q s l ⊔ graphSubspace m q s l = filtFunctionalForms m q s l := by
  refine le_antisymm
    (sup_le (prevFiltFunctionalForms_le_filtFunctionalForms m q s l)
      (graphSubspace_le_filtFunctionalForms m q s l hs)) ?_
  intro ω hω
  rw [mem_filtFunctionalForms] at hω
  let ω₀ : filtTopVertFormZero m q s l := ⟨ω, hω.2⟩
  let x := (filtTopVertFormZeroSplitGrEquiv m q s l ω₀).1
  let y := (filtTopVertFormZeroSplitGrEquiv m q s l ω₀).2
  have hω₀ : ω₀ = (filtTopVertFormZeroSplitGrEquiv m q s l).symm (x, y) :=
    ((filtTopVertFormZeroSplitGrEquiv m q s l).symm_apply_apply ω₀).symm
  have hfix : interiorEulerFilt m q s l ω₀ = ω₀ :=
    Subtype.ext ((mem_functionalForms_iff hs ω).mp hω.1)
  have hblk := congrArg (filtTopVertFormZeroSplitGrEquiv m q s l) hfix
  rw [hω₀, interiorEulerFilt_block_form, LinearEquiv.apply_symm_apply] at hblk
  have hx : interiorEulerPrevFilt m q s l x + offDiagBlock m q s l y = x := congrArg Prod.fst hblk
  have hy : gradedInteriorEuler m q s l y = y := congrArg Prod.snd hblk
  let η : LinearMap.range (gradedInteriorEuler m q s l) := ⟨y, ⟨y, hy⟩⟩
  have hsum : ω₀ =
      (filtTopVertFormZeroSplitGrEquiv m q s l).symm (interiorEulerPrevFilt m q s l x, 0) +
        (filtTopVertFormZeroSplitGrEquiv m q s l).symm (offDiagBlock m q s l η.1, η.1) := by
    conv_lhs => rw [hω₀, ← hx]
    rw [show (interiorEulerPrevFilt m q s l x + offDiagBlock m q s l y, y) =
        (interiorEulerPrevFilt m q s l x, 0) + (offDiagBlock m q s l y, y) from
      Prod.ext rfl (zero_add y).symm, map_add]
  have hcoe : ω =
      (interiorEulerPrevFilt m q s l x).1 + graphLift m q s l η := by
    have h1 := congrArg Subtype.val hsum
    rw [Submodule.coe_add, filtTopVertFormZeroSplitGrEquiv_symm_zero] at h1
    exact h1
  rw [hcoe]
  exact Submodule.add_mem_sup
    (mem_prevFiltFunctionalForms.mpr
      ⟨(mem_functionalForms_iff hs _).mpr (interiorEuler_idem hs x.1),
        (interiorEulerPrevFilt m q s l x).2⟩)
    ⟨η, rfl⟩

end BlockMatrixAndGraph

/-! ### 5. Theorem `thm:GrF`:
$\mathrm{Gr}^l \mathcal{F}^s \cong \bar{I}_l(\mathrm{Gr}^l \Omega^{m,s}_0)$ -/

section TheoremGrF

/-- Image identification (`thm:GrF`, `filt.tex:501–545`): the embedding
`grFunctionalFormsToGrTopVertFormZero` has range equal to
$\bar{I}_l(\mathrm{Gr}^l \Omega^{m,s}_0)$. -/
theorem thm_GrF_range_eq (m q s l : ℕ) (hs : 1 ≤ s) :
    LinearMap.range (grFunctionalFormsToGrTopVertFormZero m q s l) =
      (LinearMap.range (gradedInteriorEuler m q s l)).restrictScalars ℝ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨qx, rfl⟩
    induction qx using Submodule.Quotient.induction_on with
    | H ω =>
      rw [grFunctionalFormsToGrTopVertFormZero_mk]
      refine ⟨Submodule.Quotient.mk ⟨ω.1, (mem_filtFunctionalForms.mp ω.2).2⟩, ?_⟩
      rw [gradedInteriorEuler_mk]
      exact congrArg Submodule.Quotient.mk
        (Subtype.ext ((mem_functionalForms_iff hs ω.1).mp (mem_filtFunctionalForms.mp ω.2).1))
  · rintro _ ⟨ξ, rfl⟩
    let η' : LinearMap.range (gradedInteriorEuler m q s l) :=
      ⟨gradedInteriorEuler m q s l ξ, ⟨ξ, rfl⟩⟩
    have hmem : graphLift m q s l η' ∈ filtFunctionalForms m q s l :=
      graphSubspace_le_filtFunctionalForms m q s l hs ⟨η', rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨graphLift m q s l η', hmem⟩, ?_⟩
    rw [grFunctionalFormsToGrTopVertFormZero_mk]
    let z : filtTopVertFormZero m q s l :=
      (filtTopVertFormZeroSplitGrEquiv m q s l).symm (offDiagBlock m q s l η'.1, η'.1)
    change Submodule.Quotient.mk z = η'.1
    rw [← filtTopVertFormZeroSplitGrEquiv_snd m q s l z]
    simp [z]

/-- Theorem `thm:GrF` (`filt.tex:501–545`): natural $\mathbb{R}$-linear isomorphism
$\mathrm{Gr}^l \mathcal{F}^s \cong \bar{I}_l(\mathrm{Gr}^l \Omega^{m,s}_0)$. -/
noncomputable def thm_GrF_equiv (m q s l : ℕ) (hs : 1 ≤ s) :
    GrFunctionalForms m q s l ≃ₗ[ℝ] LinearMap.range (gradedInteriorEuler m q s l) :=
  let toRange : GrFunctionalForms m q s l →ₗ[ℝ] LinearMap.range (gradedInteriorEuler m q s l) :=
    (grFunctionalFormsToGrTopVertFormZero m q s l).codRestrict
      ((LinearMap.range (gradedInteriorEuler m q s l)).restrictScalars ℝ) fun x ↦ by
        rw [← thm_GrF_range_eq m q s l hs]
        exact ⟨x, rfl⟩
  let fromRange : LinearMap.range (gradedInteriorEuler m q s l) →ₗ[ℝ] GrFunctionalForms m q s l :=
    (Submodule.mkQ _).comp ((graphLift m q s l).codRestrict (filtFunctionalForms m q s l)
      fun η ↦ graphSubspace_le_filtFunctionalForms m q s l hs ⟨η, rfl⟩)
  have hright : ∀ η : LinearMap.range (gradedInteriorEuler m q s l), toRange (fromRange η) = η :=
    fun η ↦ Subtype.ext <| by
      change grFunctionalFormsToGrTopVertFormZero m q s l (Submodule.Quotient.mk
        ⟨graphLift m q s l η, graphSubspace_le_filtFunctionalForms m q s l hs ⟨η, rfl⟩⟩) = η.1
      rw [grFunctionalFormsToGrTopVertFormZero_mk]
      let z : filtTopVertFormZero m q s l :=
        (filtTopVertFormZeroSplitGrEquiv m q s l).symm (offDiagBlock m q s l η.1, η.1)
      change Submodule.Quotient.mk z = η.1
      rw [← filtTopVertFormZeroSplitGrEquiv_snd m q s l z]
      simp [z]
  LinearEquiv.ofLinearMap toRange fromRange (LinearMap.ext hright)
    (LinearMap.ext fun x ↦ grFunctionalFormsToGrTopVertFormZero_injective m q s l
      (congrArg Subtype.val (hright (toRange x))))

@[simp] theorem thm_GrF_equiv_apply (m q s l : ℕ) (hs : 1 ≤ s)
    (x : GrFunctionalForms m q s l) :
    (thm_GrF_equiv m q s l hs x : GrTopVertFormZero m q s l) =
      grFunctionalFormsToGrTopVertFormZero m q s l x := by
  rfl

@[simp] theorem thm_GrF_equiv_symm_apply (m q s l : ℕ) (hs : 1 ≤ s)
    (η : LinearMap.range (gradedInteriorEuler m q s l)) :
    (thm_GrF_equiv m q s l hs).symm η = Submodule.Quotient.mk ⟨graphLift m q s l η,
      graphSubspace_le_filtFunctionalForms m q s l hs
        (graphLift_mem_graphSubspace m q s l η)⟩ := by
  rfl

/-- The isomorphism $\Gamma_l \cong \mathrm{im}(\bar{I}_l)$ via the coordinate projection
(`filt.tex:542–544`). -/
noncomputable def graphSubspaceEquivRangeGraded (m q s l : ℕ) :
    graphSubspace m q s l ≃ₗ[ℝ] LinearMap.range (gradedInteriorEuler m q s l) :=
  (LinearEquiv.ofInjective (graphLift m q s l) (graphLift_injective m q s l)).symm

/-- The target $\bar{I}_l(\mathrm{Gr}^l \Omega^{m,s}_0)$ of `thm_GrF_equiv` is naturally an
$\mathcal{R}^\infty$-module (`thm:GrF`, `filt.tex:503`). -/
@[instance_reducible] noncomputable def thm_GrF_target_isModule (m q s l : ℕ) :
    Module (JetSmoothRing m q) (LinearMap.range (gradedInteriorEuler m q s l)) :=
  inferInstance

end TheoremGrF

/-! ### 6. Corollary `cor:GrF`: Finite Direct-Sum Decomposition of $F^l \mathcal{F}^s$ -/

section CorollaryGrF

private theorem iSup_fin_succ {α : Type*} [CompleteLattice α] {n : ℕ} (f : ℕ → α) :
    (⨆ k : Fin (n + 1), f k) = (⨆ k : Fin n, f k) ⊔ f n := by
  refine le_antisymm (iSup_le fun k ↦ ?_) (sup_le (iSup_le fun k ↦ ?_) ?_)
  · by_cases hk : k.val < n
    · exact le_sup_of_le_left (le_iSup (fun j : Fin n ↦ f j) ⟨k.val, hk⟩)
    · have hkn : k.val = n := by omega
      exact le_sup_of_le_right (by rw [hkn])
  · exact le_iSup (fun j : Fin (n + 1) ↦ f j) k.castSucc
  · exact le_iSup (fun j : Fin (n + 1) ↦ f j) (Fin.last n)

/-- Corollary `cor:GrF` (`filt.tex:547–567`), spanning part:
$F^l \mathcal{F}^s = \sum_{k=0}^l \Gamma_k$. -/
theorem cor_GrF_iSup (m q s l : ℕ) (hs : 1 ≤ s) :
    (⨆ k : Fin (l + 1), graphSubspace m q s k) = filtFunctionalForms m q s l := by
  induction l with
  | zero =>
    rw [iSup_fin_succ, iSup_of_empty, bot_sup_eq]
    simpa using sup_prevFiltFunctionalForms_graphSubspace m q s 0 hs
  | succ l ih =>
    rw [iSup_fin_succ, ih, ← prevFiltFunctionalForms_succ m q s l]
    exact sup_prevFiltFunctionalForms_graphSubspace m q s (l + 1) hs

private theorem graphSubspace_range_supIndep (m q s : ℕ) (hs : 1 ≤ s) :
    ∀ n : ℕ, (Finset.range n).SupIndep (graphSubspace m q s)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.range_add_one]
    refine (graphSubspace_range_supIndep m q s hs n).insert ?_
    cases n with
    | zero => simp
    | succ k =>
      have hsup : (Finset.range (k + 1)).sup (graphSubspace m q s) =
          ⨆ j : Fin (k + 1), graphSubspace m q s j := by
        refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (iSup_le fun j ↦ ?_)
        · exact le_iSup (fun i : Fin (k + 1) ↦ graphSubspace m q s i) ⟨j, Finset.mem_range.mp hj⟩
        · exact Finset.le_sup (f := graphSubspace m q s) (Finset.mem_range.mpr j.isLt)
      rw [hsup, cor_GrF_iSup m q s k hs, ← prevFiltFunctionalForms_succ m q s k]
      exact (disjoint_prevFiltFunctionalForms_graphSubspace m q s (k + 1)).symm

/-- Corollary `cor:GrF` (`filt.tex:547–567`), independence part:
the summands $\Gamma_0, \Gamma_1, \dots, \Gamma_l$ are linearly independent. -/
theorem cor_GrF_iSupIndep (m q s l : ℕ) (hs : 1 ≤ s) :
    iSupIndep (fun k : Fin (l + 1) ↦ graphSubspace m q s k) := by
  rw [iSupIndep_iff_supIndep]
  intro T
  have hsub : T.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range (l + 1) := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr k.isLt
  have hind := (graphSubspace_range_supIndep m q s hs (l + 1)).subset hsub
  exact Finset.supIndep_map.mp hind

private noncomputable def castRangeGraded {m q s k₁ k₂ : ℕ} (h : k₁ = k₂)
    (x : LinearMap.range (gradedInteriorEuler m q s k₁)) :
    LinearMap.range (gradedInteriorEuler m q s k₂) :=
  h ▸ x

private theorem graphLift_castRangeGraded {m q s k₁ k₂ : ℕ} (h : k₁ = k₂)
    (x : LinearMap.range (gradedInteriorEuler m q s k₁)) :
    graphLift m q s k₂ (castRangeGraded h x) = graphLift m q s k₁ x := by
  subst h
  rfl

private noncomputable def extendRangeGraded {m q s l : ℕ}
    (η₀ : (k : Fin (l + 1)) → LinearMap.range (gradedInteriorEuler m q s k))
    (η₁ : LinearMap.range (gradedInteriorEuler m q s (l + 1))) :
    (k : Fin (l + 2)) → LinearMap.range (gradedInteriorEuler m q s k) :=
  fun k ↦ if hk : k.val < l + 1 then η₀ ⟨k.val, hk⟩
    else castRangeGraded (show l + 1 = k.val by omega) η₁

private theorem graphLift_extendRangeGraded_castSucc {m q s l : ℕ}
    (η₀ : (k : Fin (l + 1)) → LinearMap.range (gradedInteriorEuler m q s k))
    (η₁ : LinearMap.range (gradedInteriorEuler m q s (l + 1))) (k : Fin (l + 1)) :
    graphLift m q s (k.castSucc : Fin (l + 2)) (extendRangeGraded η₀ η₁ k.castSucc) =
      graphLift m q s k (η₀ k) := by
  rw [extendRangeGraded]
  split_ifs with hk
  · rfl
  · exact absurd k.isLt (by simpa using hk)

private theorem graphLift_extendRangeGraded_last {m q s l : ℕ}
    (η₀ : (k : Fin (l + 1)) → LinearMap.range (gradedInteriorEuler m q s k))
    (η₁ : LinearMap.range (gradedInteriorEuler m q s (l + 1))) :
    graphLift m q s (Fin.last (l + 1)) (extendRangeGraded η₀ η₁ (Fin.last (l + 1))) =
      graphLift m q s (l + 1) η₁ := by
  rw [extendRangeGraded]
  split_ifs with hk
  · exfalso; simp at hk
  · exact graphLift_castRangeGraded _ _

private theorem exists_sum_graphLift (m q s : ℕ) (hs : 1 ≤ s) :
    ∀ (l : ℕ) (ω : filtFunctionalForms m q s l),
      ∃ η : (k : Fin (l + 1)) → LinearMap.range (gradedInteriorEuler m q s k),
        ω.1 = ∑ k : Fin (l + 1), graphLift m q s k (η k)
  | 0, ω => by
    have h0 : filtFunctionalForms m q s 0 = graphSubspace m q s 0 := by
      simpa using (sup_prevFiltFunctionalForms_graphSubspace m q s 0 hs).symm
    have hmem : ω.1 ∈ graphSubspace m q s 0 := by
      rw [← h0]
      exact ω.2
    obtain ⟨η₀, hη₀⟩ := mem_graphSubspace.mp hmem
    refine ⟨fun k ↦ castRangeGraded (congrArg Fin.val (Fin.eq_zero k).symm) η₀, ?_⟩
    rw [Fin.sum_univ_one, graphLift_castRangeGraded]
    exact hη₀.symm
  | l + 1, ω => by
    have hmem : ω.1 ∈ prevFiltFunctionalForms m q s (l + 1) ⊔ graphSubspace m q s (l + 1) := by
      rw [sup_prevFiltFunctionalForms_graphSubspace m q s (l + 1) hs]
      exact ω.2
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
    rw [prevFiltFunctionalForms_succ] at hu
    obtain ⟨η₀, hη₀⟩ := exists_sum_graphLift m q s hs l ⟨u, hu⟩
    change u = ∑ k : Fin (l + 1), graphLift m q s k (η₀ k) at hη₀
    obtain ⟨η₁, hη₁⟩ := mem_graphSubspace.mp hv
    refine ⟨extendRangeGraded η₀ η₁, ?_⟩
    rw [← huv, Fin.sum_univ_castSucc, graphLift_extendRangeGraded_last, hη₁, hη₀]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (graphLift_extendRangeGraded_castSucc η₀ η₁ k).symm

/-- Corollary `cor:GrF` (`filt.tex:553–556`): unique decomposition of any
$\omega \in F^l \mathcal{F}^s$ as $\sum_{k=0}^l \mathrm{graphLift}_k(\eta_k)$ with
$\eta_k \in \mathrm{im}(\bar{I}_k)$. -/
theorem cor_GrF_unique_decomp (m q s l : ℕ) (hs : 1 ≤ s) (ω : filtFunctionalForms m q s l) :
    ∃! η : (k : Fin (l + 1)) → LinearMap.range (gradedInteriorEuler m q s k),
      ω.1 = ∑ k : Fin (l + 1), graphLift m q s k (η k) := by
  obtain ⟨η, hη⟩ := exists_sum_graphLift m q s hs l ω
  refine ⟨η, hη, fun η' hη' ↦ ?_⟩
  have hsum : ∑ k : Fin (l + 1), graphLift m q s k (η' k) =
      ∑ k : Fin (l + 1), graphLift m q s k (η k) := hη'.symm.trans hη
  have hcomp := (iSupIndep_iff_finsetSum_eq_imp_eq
      (fun k : Fin (l + 1) ↦ graphSubspace m q s k)).mp (cor_GrF_iSupIndep m q s l hs)
    Finset.univ (fun k ↦ graphLift m q s k (η' k)) (fun k ↦ graphLift m q s k (η k))
    (fun k _ ↦ ⟨⟨η' k, rfl⟩, ⟨η k, rfl⟩⟩) hsum
  funext k
  exact graphLift_injective m q s k (hcomp k (Finset.mem_univ k))

/-- Corollary `cor:GrF` (`filt.tex:557`): vanishing of $\omega = \sum_{k=0}^l \omega_k$ is
equivalent to vanishing of every component $\omega_k \in \Gamma_k$. -/
theorem cor_GrF_sum_eq_zero_iff_graphLift (m q s l : ℕ) (hs : 1 ≤ s)
    (η : (k : Fin (l + 1)) → LinearMap.range (gradedInteriorEuler m q s k)) :
    (∑ k : Fin (l + 1), graphLift m q s k (η k) = 0) ↔
      (∀ k : Fin (l + 1), graphLift m q s k (η k) = 0) := by
  refine ⟨fun h k ↦ ?_, fun h ↦ Finset.sum_eq_zero fun k _ ↦ h k⟩
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
      (fun k : Fin (l + 1) ↦ graphSubspace m q s k)).mp (cor_GrF_iSupIndep m q s l hs)
    Finset.univ (fun k ↦ graphLift m q s k (η k)) (fun k _ ↦ ⟨η k, rfl⟩) h k (Finset.mem_univ k)

/-- Corollary `cor:GrF` (`filt.tex:557–558`): vanishing of
$\omega = \sum_{k=0}^l \mathrm{graphLift}_k(\eta_k)$ is equivalent to $\eta_k = 0$ in
$\bar{I}_k(\mathrm{Gr}^k \Omega^{m,s}_0)$ for all $0 \le k \le l$. -/
theorem cor_GrF_eq_zero_iff (m q s l : ℕ) (hs : 1 ≤ s)
    (η : (k : Fin (l + 1)) → LinearMap.range (gradedInteriorEuler m q s k)) :
    (∑ k : Fin (l + 1), graphLift m q s k (η k) = 0) ↔
      (∀ k : Fin (l + 1), η k = 0) := by
  rw [cor_GrF_sum_eq_zero_iff_graphLift m q s l hs]
  refine forall_congr' fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk, map_zero]⟩
  exact graphLift_injective m q s k (hk.trans (map_zero _).symm)

end CorollaryGrF

end Papers.arxiv_2512_24931
