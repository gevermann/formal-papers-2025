module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "Parametric General
   Fractional Calculus: Nonlocal Operators Acting on Function with Respect to Another Function",
   arXiv:2509.12218 (v1), https://arxiv.org/abs/2509.12218, DOI:
   https://doi.org/10.1007/s40314-024-02725-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PsiCaputo
public import PaperLib.Analysis.FractionalCalculus.SoninLuchko
public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Definitions, Substitution Operator, and Special Cases of Parametric GFC

Formalizes Sections 2.1–2.3, 3.1, and 3.2 of Vasily E. Tarasov, *Parametric General Fractional
Calculus: Nonlocal Operators Acting on Function with Respect to Another Function*
(`arXiv:2509.12218v1`, Computational and Applied Mathematics 43 (2024) 183):

- Section 2.1: Parametric scale class `IsParametricScale` (building on canonical
  `MeasureTheory.IsPsiScale`) and parametric Luchko weighted spaces $C_{-1, g}(a, b]$,
  $C_{-1, g}[a, b)$, $C^1_{-1, g}(a, b]$, and $C^1_{-1, g}[a, b)$, together with their exact
  characterizations under the inverse substitution operator $Q_g^{-1}$.
- Section 2.2: Sonin and Luchko kernel sets (`IsSoninPairOn`, `IsLuchkoPair`), power-law kernel
  pair example, and scaled swap symmetry.
- Section 2.3: Substitution operators $Q_g$ (`substOp`) and $Q_g^{-1}$ (`substInvOp`), shift
  operator example, and Proposition 1.
- Section 3.1: Left- and right-sided parametric general fractional integrals (`paramLeftGFI`,
  `paramRightGFI`), Riemann–Liouville parametric general fractional derivatives (`paramLeftGFDRL`,
  `paramRightGFDRL`), Caputo parametric general fractional derivatives (`paramLeftGFDCaputo`,
  `paramRightGFDCaputo`), and their integral representations.
- Section 3.2: Special cases for $g(x) = x$, power-law kernels (bridging to canonical
  `MeasureTheory.psiRiemannLiouvilleIntegral` and `MeasureTheory.psiCaputoDeriv`), Hadamard
  logarithmic scale $g(x) = \ln(x / a)$, and Erdélyi–Kober power scale $g(x) = x^\sigma$.

## Main declarations

- `Papers.arxiv_2509_12218.IsParametricScale`
- `Papers.arxiv_2509_12218.MemParamLuchkoLeft`,
  `Papers.arxiv_2509_12218.MemParamLuchkoRight`,
  `Papers.arxiv_2509_12218.MemParamLuchkoC1Left`,
  `Papers.arxiv_2509_12218.MemParamLuchkoC1Right`
- `Papers.arxiv_2509_12218.substOp`, `Papers.arxiv_2509_12218.substInvOp`,
  `Papers.arxiv_2509_12218.paramDeriv_substOp_eq_substOp_deriv`
- `Papers.arxiv_2509_12218.paramLeftGFI`, `Papers.arxiv_2509_12218.paramRightGFI`,
  `Papers.arxiv_2509_12218.paramLeftGFDRL`, `Papers.arxiv_2509_12218.paramRightGFDRL`,
  `Papers.arxiv_2509_12218.paramLeftGFDCaputo`,
  `Papers.arxiv_2509_12218.paramRightGFDCaputo`

## Source correspondence

* `arXiv:2509.12218v1`:
  - Section 2.1: `IsParametricScale`, `MemParamLuchkoLeft`, `MemParamLuchkoRight`,
    `MemParamLuchkoC1Left`, `MemParamLuchkoC1Right`.
  - Section 2.2, Definitions 1–2: bridged to `MeasureTheory.IsSoninPairOn`,
    `MeasureTheory.IsLuchkoPair`, `MeasureTheory.soninPowerKernel`,
    `MeasureTheory.isLuchkoPair_soninPowerKernel`, and `MeasureTheory.IsLuchkoPair.swap_scale`.
  - Section 2.3, Definition 3 and Proposition 1: `substOp`, `substInvOp`, `substInvOp_substOp`,
    `substOp_substInvOp`, `paramDeriv_substOp_eq_substOp_deriv`.
  - Section 3.1, Definitions 4–7: `paramLeftGFI`, `paramRightGFI`, `paramLeftGFDRL`,
    `paramRightGFDRL`, `paramLeftGFDCaputo`, `paramRightGFDCaputo`,
    `paramLeftGFDCaputo_eq_paramLeftGFI`, `paramRightGFDCaputo_eq_paramRightGFI`.
  - Section 3.2: `paramLeftGFDRL_id`, `paramRightGFDRL_id`,
    `paramLeftGFI_powerKernel_eq_psiRiemannLiouvilleIntegral`,
    `paramLeftGFDCaputo_powerKernel_eq_psiCaputoDeriv`, `isPsiScale_hadamardLog`,
    `isPsiScale_erdelyiKoberPower`.
-/

public section

open Filter Set MeasureTheory PaperLib.MeasureTheory
open scoped Topology

namespace Papers.arxiv_2509_12218

/-! ### Section 2.1: Parametric Scale Functions and Weighted Function Spaces -/

section Spaces

/-- Positive increasing $C^1$ parametric scale function $g \in \mathcal{G}(a, b]$ (or
$\mathcal{G}[a, b)$): $g$ satisfies `MeasureTheory.IsPsiScale g a b` (strictly positive
continuous derivative on $[a, b]$ with $a < b$) and is positive on $(a, b)$. -/
def IsParametricScale (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  IsPsiScale g a b ∧ ∀ x ∈ Ioo a b, 0 < g x

lemma isParametricScale_def (g : ℝ → ℝ) (a b : ℝ) :
    IsParametricScale g a b = (IsPsiScale g a b ∧ ∀ x ∈ Ioo a b, 0 < g x) := by
  rw [IsParametricScale]

@[simp, grind =] theorem isParametricScale_iff {g : ℝ → ℝ} {a b : ℝ} :
    IsParametricScale g a b ↔ IsPsiScale g a b ∧ ∀ x ∈ Ioo a b, 0 < g x := by
  rw [IsParametricScale]

/-- Underlying `MeasureTheory.IsPsiScale` of a positive parametric scale. -/
theorem IsParametricScale.isPsiScale {g : ℝ → ℝ} {a b : ℝ} (hg : IsParametricScale g a b) :
    IsPsiScale g a b := hg.1

/-- Left-endpoint parametric Luchko space $C_{-1, g}(a, b]$: there exist $p > -1$ and
$m \in C[a, b]$ such that $f(x) = (g(x) - g(a))^p m(x)$ for all $x \in (a, b]$. -/
def MemParamLuchkoLeft (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
    ∀ x ∈ Ioc a b, f x = (g x - g a) ^ p * m x

lemma memParamLuchkoLeft_def (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    MemParamLuchkoLeft g a b f =
      (∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ioc a b, f x = (g x - g a) ^ p * m x) := by
  rw [MemParamLuchkoLeft]

@[simp, grind =] theorem memParamLuchkoLeft_iff {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ} :
    MemParamLuchkoLeft g a b f ↔
      ∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ioc a b, f x = (g x - g a) ^ p * m x := by
  rw [MemParamLuchkoLeft]

/-- Right-endpoint parametric Luchko space $C_{-1, g}[a, b)$: there exist $q > -1$ and
$m \in C[a, b]$ such that $f(x) = (g(b) - g(x))^q m(x)$ for all $x \in [a, b)$. -/
def MemParamLuchkoRight (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ q : ℝ, -1 < q ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
    ∀ x ∈ Ico a b, f x = (g b - g x) ^ q * m x

lemma memParamLuchkoRight_def (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    MemParamLuchkoRight g a b f =
      (∃ q : ℝ, -1 < q ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ico a b, f x = (g b - g x) ^ q * m x) := by
  rw [MemParamLuchkoRight]

@[simp, grind =] theorem memParamLuchkoRight_iff {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ} :
    MemParamLuchkoRight g a b f ↔
      ∃ q : ℝ, -1 < q ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ico a b, f x = (g b - g x) ^ q * m x := by
  rw [MemParamLuchkoRight]

/-- Left-endpoint parametric differentiable Luchko space $C^1_{-1, g}(a, b]$: $f$ is continuous
on $[a, b]$, differentiable on $(a, b)$, and $f'(x) = (g(x) - g(a))^p v(x)$ on $(a, b)$ for some
$p > -1$ and $v \in C[a, b]$. -/
def MemParamLuchkoC1Left (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧
    (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
    ∃ p : ℝ, -1 < p ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
      ∀ x ∈ Ioo a b, deriv f x = (g x - g a) ^ p * v x

lemma memParamLuchkoC1Left_def (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    MemParamLuchkoC1Left g a b f =
      (ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ p : ℝ, -1 < p ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (g x - g a) ^ p * v x) := by
  rw [MemParamLuchkoC1Left]

@[simp, grind =] theorem memParamLuchkoC1Left_iff {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ} :
    MemParamLuchkoC1Left g a b f ↔
      ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ p : ℝ, -1 < p ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (g x - g a) ^ p * v x := by
  rw [MemParamLuchkoC1Left]

/-- Right-endpoint parametric differentiable Luchko space $C^1_{-1, g}[a, b)$: $f$ is continuous
on $[a, b]$, differentiable on $(a, b)$, and $f'(x) = (g(b) - g(x))^q v(x)$ on $(a, b)$ for some
$q > -1$ and $v \in C[a, b]$. -/
def MemParamLuchkoC1Right (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧
    (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
    ∃ q : ℝ, -1 < q ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
      ∀ x ∈ Ioo a b, deriv f x = (g b - g x) ^ q * v x

lemma memParamLuchkoC1Right_def (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    MemParamLuchkoC1Right g a b f =
      (ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ q : ℝ, -1 < q ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (g b - g x) ^ q * v x) := by
  rw [MemParamLuchkoC1Right]

@[simp, grind =] theorem memParamLuchkoC1Right_iff {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ} :
    MemParamLuchkoC1Right g a b f ↔
      ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ q : ℝ, -1 < q ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (g b - g x) ^ q * v x := by
  rw [MemParamLuchkoC1Right]

/-- Every $f \in C^1_{-1, g}(a, b]$ belongs to $C_{-1, g}(a, b]$. -/
theorem MemParamLuchkoC1Left.to_memParamLuchkoLeft {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : MemParamLuchkoC1Left g a b f) : MemParamLuchkoLeft g a b f :=
  ⟨0, by norm_num, f, hf.1, fun _ _ ↦ by simp⟩

/-- Every $f \in C^1_{-1, g}[a, b)$ belongs to $C_{-1, g}[a, b)$. -/
theorem MemParamLuchkoC1Right.to_memParamLuchkoRight {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : MemParamLuchkoC1Right g a b f) : MemParamLuchkoRight g a b f :=
  ⟨0, by norm_num, f, hf.1, fun _ _ ↦ by simp⟩

/-- Bridge to canonical `MeasureTheory.MemPsiWeightedContinuousOn`. -/
theorem memParamLuchkoLeft_iff_exists_memPsiWeightedContinuousOn {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hg : IsPsiScale g a b) :
    MemParamLuchkoLeft g a b f ↔ ∃ μ : ℝ, μ < 1 ∧ MemPsiWeightedContinuousOn g μ a b f := by
  constructor
  · rintro ⟨p, hp, m, hm, hfm⟩
    refine ⟨-p, by linarith, memPsiWeightedContinuousOn_iff.mpr ⟨m, hm, fun x hx ↦ ?_⟩⟩
    have hpos : 0 < g x - g a :=
      sub_pos.mpr (hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioc_subset_Icc_self hx) hx.1)
    rw [hfm x hx, smul_eq_mul, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
      one_mul]
  · rintro ⟨μ, hμ, hmem⟩
    rcases memPsiWeightedContinuousOn_iff.mp hmem with ⟨m, hm, hfm⟩
    refine ⟨-μ, by linarith, m, hm, fun x hx ↦ ?_⟩
    have hpos : 0 < g x - g a :=
      sub_pos.mpr (hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioc_subset_Icc_self hx) hx.1)
    rw [hfm x hx, smul_eq_mul, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
      one_mul]

end Spaces

/-! ### Section 2.3: Substitution Operator and Proposition 1 -/

section Substitution

/-- Substitution operator $(Q_g f)(x) = f(g(x))$ (Definition 3). -/
def substOp (g : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (g x)

lemma substOp_def (g f : ℝ → ℝ) : substOp g f = fun x ↦ f (g x) := by
  ext x; rw [substOp]

@[simp, grind =] theorem substOp_apply (g f : ℝ → ℝ) (x : ℝ) : substOp g f x = f (g x) := by
  rw [substOp]

/-- Inverse substitution operator $(Q_g^{-1} f)(y) = f(g^{-1}(y))$ on $[g(a), g(b)]$
(Definition 3), using `MeasureTheory.IsPsiScale.invFun`. -/
noncomputable def substInvOp (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  f (IsPsiScale.invFun g a b y)

lemma substInvOp_def (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    substInvOp g a b f = fun y ↦ f (IsPsiScale.invFun g a b y) := by
  ext y; rw [substInvOp]

@[simp, grind =] theorem substInvOp_apply (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    substInvOp g a b f y = f (IsPsiScale.invFun g a b y) := by
  rw [substInvOp]

/-- Left-inverse law $(Q_g^{-1} Q_g f)(y) = f(y)$ on $[g(a), g(b)]$. -/
theorem substInvOp_substOp {g : ℝ → ℝ} {a b y : ℝ} (hg : IsPsiScale g a b)
    (hy : y ∈ Icc (g a) (g b)) (f : ℝ → ℝ) :
    substInvOp g a b (substOp g f) y = f y := by
  rw [substInvOp_apply, substOp_apply, hg.apply_invFun hy]

/-- Right-inverse law $(Q_g Q_g^{-1} f)(x) = f(x)$ on $[a, b]$. -/
theorem substOp_substInvOp {g : ℝ → ℝ} {a b x : ℝ} (hg : IsPsiScale g a b)
    (hx : x ∈ Icc a b) (f : ℝ → ℝ) :
    substOp g (substInvOp g a b f) x = f x := by
  rw [substOp_apply, substInvOp_apply, hg.invFun_apply hx]

/-- Exact characterization of $C_{-1, g}(a, b]$ via $Q_g^{-1}$:
$f \in C_{-1, g}(a, b] \iff Q_g^{-1} f \in C_{-1}(g(a), g(b)]$. -/
theorem memParamLuchkoLeft_iff_substInvOp {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hg : IsPsiScale g a b) :
    MemParamLuchkoLeft g a b f ↔ MemLuchkoLeft (g a) (g b) (substInvOp g a b f) := by
  rw [memParamLuchkoLeft_iff_exists_memPsiWeightedContinuousOn hg,
    memLuchkoLeft_iff_exists_memWeightedContinuousOn]
  constructor <;> rintro ⟨μ, hμ, h⟩
  · exact ⟨μ, hμ, (memPsiWeightedContinuousOn_iff_comp_invFun hg).mp h⟩
  · exact ⟨μ, hμ, (memPsiWeightedContinuousOn_iff_comp_invFun hg).mpr h⟩

/-- Exact characterization of $C_{-1, g}[a, b)$ via $Q_g^{-1}$:
$f \in C_{-1, g}[a, b) \iff Q_g^{-1} f \in C_{-1}[g(a), g(b))$. -/
theorem memParamLuchkoRight_iff_substInvOp {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hg : IsPsiScale g a b) :
    MemParamLuchkoRight g a b f ↔ MemLuchkoRight (g a) (g b) (substInvOp g a b f) := by
  rw [memLuchkoRight_iff]
  constructor
  · rintro ⟨q, hq, m, hm, hfm⟩
    refine ⟨q, hq, substInvOp g a b m,
      hm.comp hg.continuousOn_invFun (fun y hy ↦ hg.invFun_mem_Icc hy), fun y hy ↦ ?_⟩
    have hy' : IsPsiScale.invFun g a b y ∈ Ico a b := by
      have hmem := hg.invFun_mem_Icc (Ico_subset_Icc_self hy)
      refine ⟨hmem.1, lt_of_le_of_ne hmem.2 ?_⟩
      intro heq
      have := hg.apply_invFun (Ico_subset_Icc_self hy)
      rw [heq] at this
      exact hy.2.ne this.symm
    rw [substInvOp_apply, substInvOp_apply, hfm _ hy', hg.apply_invFun (Ico_subset_Icc_self hy),
      smul_eq_mul]
  · rintro ⟨q, hq, m, hm, hfm⟩
    refine ⟨q, hq, substOp g m,
      hm.comp hg.continuousOn (fun x hx ↦ hg.image_Icc ▸ mem_image_of_mem g hx), fun x hx ↦ ?_⟩
    have hx' : g x ∈ Ico (g a) (g b) :=
      ⟨hg.strictMonoOn.monotoneOn ⟨le_rfl, hg.lt.le⟩ (Ico_subset_Icc_self hx) hx.1,
        hg.strictMonoOn (Ico_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
    have h := hfm (g x) hx'
    rw [substInvOp_apply, hg.invFun_apply (Ico_subset_Icc_self hx), smul_eq_mul] at h
    exact h

/-- Exact characterization of $C^1_{-1, g}(a, b]$ via $Q_g^{-1}$:
$f \in C^1_{-1, g}(a, b] \iff Q_g^{-1} f \in C^1_{-1}(g(a), g(b)]$. -/
theorem memParamLuchkoC1Left_iff_substInvOp {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hg : IsPsiScale g a b) :
    MemParamLuchkoC1Left g a b f ↔ MemLuchkoC1Left (g a) (g b) (substInvOp g a b f) := by
  rw [memLuchkoC1Left_iff]
  have hmaps_inv : MapsTo (IsPsiScale.invFun g a b) (Icc (g a) (g b)) (Icc a b) :=
    fun _ hy ↦ hg.invFun_mem_Icc hy
  have hmaps_g : MapsTo g (Icc a b) (Icc (g a) (g b)) :=
    fun x hx ↦ hg.image_Icc ▸ mem_image_of_mem g hx
  constructor
  · rintro ⟨hcont, hdiff, p, hp, v, hv, hfv⟩
    have hcont' : ContinuousOn (substInvOp g a b f) (Icc (g a) (g b)) :=
      hcont.comp hg.continuousOn_invFun hmaps_inv
    have hderiv_inv : ∀ y ∈ Ioo (g a) (g b),
        HasDerivAt (substInvOp g a b f)
          (deriv f (IsPsiScale.invFun g a b y) * (deriv g (IsPsiScale.invFun g a b y))⁻¹) y :=
      fun y hy ↦ by
        have hy_oo : IsPsiScale.invFun g a b y ∈ Ioo a b :=
          hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy
        exact (hdiff _ hy_oo).hasDerivAt.comp y (hg.hasDerivAt_invFun hy)
    refine ⟨hcont', fun y hy ↦ (hderiv_inv y hy).differentiableAt,
      p, hp, fun y ↦ v (IsPsiScale.invFun g a b y) * (deriv g (IsPsiScale.invFun g a b y))⁻¹,
      (hv.comp hg.continuousOn_invFun hmaps_inv).mul
        ((hg.continuousOn_deriv.comp hg.continuousOn_invFun hmaps_inv).inv₀ fun y hy ↦
          (hg.deriv_pos _ (hg.invFun_mem_Icc hy)).ne'),
      fun y hy ↦ ?_⟩
    have hy_oo : IsPsiScale.invFun g a b y ∈ Ioo a b :=
      hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy
    rw [(hderiv_inv y hy).deriv, hfv _ hy_oo, hg.apply_invFun (Ioo_subset_Icc_self hy), smul_eq_mul]
    ring
  · rintro ⟨hcont, hdiff, p, hp, v, hv, hfv⟩
    have hcont' : ContinuousOn f (Icc a b) :=
      (hcont.comp hg.continuousOn hmaps_g).congr fun x hx ↦ (substOp_substInvOp hg hx f).symm
    have hderiv_f : ∀ x ∈ Ioo a b,
        HasDerivAt f (deriv (substInvOp g a b f) (g x) * deriv g x) x := fun x hx ↦ by
      have hgx : g x ∈ Ioo (g a) (g b) :=
        ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
          hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
      have hd := (hdiff (g x) hgx).hasDerivAt.comp x (hg.hasDerivAt_of_mem_Ioo hx)
      have heq : f =ᶠ[𝓝 x] (substInvOp g a b f ∘ g) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
        exact (substOp_substInvOp hg (Ioo_subset_Icc_self hu) f).symm
      exact hd.congr_of_eventuallyEq heq
    refine ⟨hcont', fun x hx ↦ (hderiv_f x hx).differentiableAt,
      p, hp, fun x ↦ v (g x) * deriv g x,
      (hv.comp hg.continuousOn hmaps_g).mul hg.continuousOn_deriv, fun x hx ↦ ?_⟩
    have hgx : g x ∈ Ioo (g a) (g b) :=
      ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
        hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
    rw [(hderiv_f x hx).deriv, hfv (g x) hgx, smul_eq_mul]; ring

/-- Exact characterization of $C^1_{-1, g}[a, b)$ via $Q_g^{-1}$:
$f \in C^1_{-1, g}[a, b) \iff Q_g^{-1} f \in C^1_{-1}[g(a), g(b))$. -/
theorem memParamLuchkoC1Right_iff_substInvOp {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hg : IsPsiScale g a b) :
    MemParamLuchkoC1Right g a b f ↔ MemLuchkoC1Right (g a) (g b) (substInvOp g a b f) := by
  rw [memLuchkoC1Right_iff]
  have hmaps_inv : MapsTo (IsPsiScale.invFun g a b) (Icc (g a) (g b)) (Icc a b) :=
    fun _ hy ↦ hg.invFun_mem_Icc hy
  have hmaps_g : MapsTo g (Icc a b) (Icc (g a) (g b)) :=
    fun x hx ↦ hg.image_Icc ▸ mem_image_of_mem g hx
  constructor
  · rintro ⟨hcont, hdiff, q, hq, v, hv, hfv⟩
    have hcont' : ContinuousOn (substInvOp g a b f) (Icc (g a) (g b)) :=
      hcont.comp hg.continuousOn_invFun hmaps_inv
    have hderiv_inv : ∀ y ∈ Ioo (g a) (g b),
        HasDerivAt (substInvOp g a b f)
          (deriv f (IsPsiScale.invFun g a b y) * (deriv g (IsPsiScale.invFun g a b y))⁻¹) y :=
      fun y hy ↦ by
        have hy_oo : IsPsiScale.invFun g a b y ∈ Ioo a b :=
          hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy
        exact (hdiff _ hy_oo).hasDerivAt.comp y (hg.hasDerivAt_invFun hy)
    refine ⟨hcont', fun y hy ↦ (hderiv_inv y hy).differentiableAt,
      q, hq, fun y ↦ v (IsPsiScale.invFun g a b y) * (deriv g (IsPsiScale.invFun g a b y))⁻¹,
      (hv.comp hg.continuousOn_invFun hmaps_inv).mul
        ((hg.continuousOn_deriv.comp hg.continuousOn_invFun hmaps_inv).inv₀ fun y hy ↦
          (hg.deriv_pos _ (hg.invFun_mem_Icc hy)).ne'),
      fun y hy ↦ ?_⟩
    have hy_oo : IsPsiScale.invFun g a b y ∈ Ioo a b :=
      hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy
    rw [(hderiv_inv y hy).deriv, hfv _ hy_oo, hg.apply_invFun (Ioo_subset_Icc_self hy), smul_eq_mul]
    ring
  · rintro ⟨hcont, hdiff, q, hq, v, hv, hfv⟩
    have hcont' : ContinuousOn f (Icc a b) :=
      (hcont.comp hg.continuousOn hmaps_g).congr fun x hx ↦ (substOp_substInvOp hg hx f).symm
    have hderiv_f : ∀ x ∈ Ioo a b,
        HasDerivAt f (deriv (substInvOp g a b f) (g x) * deriv g x) x := fun x hx ↦ by
      have hgx : g x ∈ Ioo (g a) (g b) :=
        ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
          hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
      have hd := (hdiff (g x) hgx).hasDerivAt.comp x (hg.hasDerivAt_of_mem_Ioo hx)
      have heq : f =ᶠ[𝓝 x] (substInvOp g a b f ∘ g) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
        exact (substOp_substInvOp hg (Ioo_subset_Icc_self hu) f).symm
      exact hd.congr_of_eventuallyEq heq
    refine ⟨hcont', fun x hx ↦ (hderiv_f x hx).differentiableAt,
      q, hq, fun x ↦ v (g x) * deriv g x,
      (hv.comp hg.continuousOn hmaps_g).mul hg.continuousOn_deriv, fun x hx ↦ ?_⟩
    have hgx : g x ∈ Ioo (g a) (g b) :=
      ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
        hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
    rw [(hderiv_f x hx).deriv, hfv (g x) hgx, smul_eq_mul]; ring

/-- **Proposition 1**:
for an increasing $C^1$ scale $g$ on $[a, b]$, $u \in (a, b)$, and $F$ differentiable at $g(u)$,
$\frac{1}{g'(u)} \frac{\mathrm{d}}{\mathrm{d}u} (Q_g F)(u) = (Q_g F')(u)$. -/
theorem paramDeriv_substOp_eq_substOp_deriv {g F : ℝ → ℝ} {a b u : ℝ}
    (hg : IsPsiScale g a b) (hu : u ∈ Ioo a b) (hF : DifferentiableAt ℝ F (g u)) :
    (deriv g u)⁻¹ * deriv (substOp g F) u = substOp g (deriv F) u := by
  have hd : HasDerivAt (substOp g F) (deriv F (g u) * deriv g u) u :=
    hF.hasDerivAt.comp u (hg.hasDerivAt_of_mem_Ioo hu)
  have hpos : deriv g u ≠ 0 := (hg.deriv_pos u (Ioo_subset_Icc_self hu)).ne'
  rw [hd.deriv, substOp_apply]
  field_simp [hpos]

end Substitution

/-! ### Section 3.1: Parametric General Fractional Operators -/

section ParametricOperators

/-- Left-sided parametric general fractional integral of $f$ with respect to $g$ (Definition 4):
$(I_{a+, g}^{(M)} f)(x) = \int_a^x M(g(x) - g(u))\,f(u)\,g'(u)\,\mathrm{d}u$. -/
noncomputable def paramLeftGFI (M : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in a..x, M (g x - g u) * f u * deriv g u

lemma paramLeftGFI_def (M : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) :
    paramLeftGFI M a g f = fun x ↦ ∫ u in a..x, M (g x - g u) * f u * deriv g u := by
  ext x; rw [paramLeftGFI]

@[simp, grind =] theorem paramLeftGFI_apply (M : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramLeftGFI M a g f x = ∫ u in a..x, M (g x - g u) * f u * deriv g u := by
  rw [paramLeftGFI]

@[grind =] theorem paramLeftGFI_same (M : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) :
    paramLeftGFI M a g f a = 0 := by simp

/-- Right-sided parametric general fractional integral of $f$ with respect to $g$ (Definition 5):
$(I_{b-, g}^{(M)} f)(x) = \int_x^b M(g(u) - g(x))\,f(u)\,g'(u)\,\mathrm{d}u$. -/
noncomputable def paramRightGFI (M : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in x..b, M (g u - g x) * f u * deriv g u

lemma paramRightGFI_def (M : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) :
    paramRightGFI M b g f = fun x ↦ ∫ u in x..b, M (g u - g x) * f u * deriv g u := by
  ext x; rw [paramRightGFI]

@[simp, grind =] theorem paramRightGFI_apply (M : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramRightGFI M b g f x = ∫ u in x..b, M (g u - g x) * f u * deriv g u := by
  rw [paramRightGFI]

@[grind =] theorem paramRightGFI_same (M : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) :
    paramRightGFI M b g f b = 0 := by simp

/-- Left-sided parametric Riemann–Liouville GFD (Definition 6):
$(D_{a+, g}^{(K)} f)(x) = \frac{1}{g'(x)} \frac{\mathrm{d}}{\mathrm{d}x}
(I_{a+, g}^{(K)} f)(x)$. -/
noncomputable def paramLeftGFDRL (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv g x)⁻¹ * deriv (paramLeftGFI K a g f) x

lemma paramLeftGFDRL_def (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) :
    paramLeftGFDRL K a g f = fun x ↦ (deriv g x)⁻¹ * deriv (paramLeftGFI K a g f) x := by
  ext x; rw [paramLeftGFDRL]

@[simp, grind =] theorem paramLeftGFDRL_apply (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramLeftGFDRL K a g f x = (deriv g x)⁻¹ * deriv (paramLeftGFI K a g f) x := by
  rw [paramLeftGFDRL]

/-- Right-sided parametric Riemann–Liouville GFD (Definition 6):
$(D_{b-, g}^{(K)} f)(x) = -\frac{1}{g'(x)} \frac{\mathrm{d}}{\mathrm{d}x}
(I_{b-, g}^{(K)} f)(x)$. -/
noncomputable def paramRightGFDRL (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv g x)⁻¹ * deriv (paramRightGFI K b g f) x

lemma paramRightGFDRL_def (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) :
    paramRightGFDRL K b g f = fun x ↦ -(deriv g x)⁻¹ * deriv (paramRightGFI K b g f) x := by
  ext x; rw [paramRightGFDRL]

@[simp, grind =] theorem paramRightGFDRL_apply (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramRightGFDRL K b g f x = -(deriv g x)⁻¹ * deriv (paramRightGFI K b g f) x := by
  rw [paramRightGFDRL]

/-- Left-sided parametric Caputo GFD (Definition 7):
$(D_{a+, g}^{(K),*} f)(x) = \int_a^x K(g(x) - g(u))\,f'(u)\,\mathrm{d}u$. -/
noncomputable def paramLeftGFDCaputo (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in a..x, K (g x - g u) * deriv f u

lemma paramLeftGFDCaputo_def (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) :
    paramLeftGFDCaputo K a g f = fun x ↦ ∫ u in a..x, K (g x - g u) * deriv f u := by
  ext x; rw [paramLeftGFDCaputo]

@[simp, grind =] theorem paramLeftGFDCaputo_apply (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramLeftGFDCaputo K a g f x = ∫ u in a..x, K (g x - g u) * deriv f u := by
  rw [paramLeftGFDCaputo]

/-- Right-sided parametric Caputo GFD (Definition 7):
$(D_{b-, g}^{(K),*} f)(x) = -\int_x^b K(g(u) - g(x))\,f'(u)\,\mathrm{d}u$. -/
noncomputable def paramRightGFDCaputo (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ u in x..b, K (g u - g x) * deriv f u

lemma paramRightGFDCaputo_def (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) :
    paramRightGFDCaputo K b g f = fun x ↦ -∫ u in x..b, K (g u - g x) * deriv f u := by
  ext x; rw [paramRightGFDCaputo]

@[simp, grind =] theorem paramRightGFDCaputo_apply (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramRightGFDCaputo K b g f x = -∫ u in x..b, K (g u - g x) * deriv f u := by
  rw [paramRightGFDCaputo]

/-- Representation of the left-sided parametric Caputo GFD via the parametric GFI
(Section 3.1, L658–660):
$(D_{a+, g}^{(K),*} f)(x) = (I_{a+, g}^{(K)} (u \mapsto (g'(u))^{-1} f'(u)))(x)$. -/
theorem paramLeftGFDCaputo_eq_paramLeftGFI {K g f : ℝ → ℝ} {a b x : ℝ}
    (hg : IsPsiScale g a b) (hx : x ∈ Icc a b) :
    paramLeftGFDCaputo K a g f x =
      paramLeftGFI K a g (fun u ↦ (deriv g u)⁻¹ * deriv f u) x := by
  rw [paramLeftGFDCaputo_apply, paramLeftGFI_apply,
    intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hpos : deriv g u ≠ 0 := (hg.deriv_pos u ⟨hu.1.le, hu.2.le.trans hx.2⟩).ne'
  field_simp [hpos]

/-- Representation of the right-sided parametric Caputo GFD via the parametric GFI
(Section 3.1, L663–665):
$(D_{b-, g}^{(K),*} f)(x) = -(I_{b-, g}^{(K)} (u \mapsto (g'(u))^{-1} f'(u)))(x)$. -/
theorem paramRightGFDCaputo_eq_paramRightGFI {K g f : ℝ → ℝ} {a b x : ℝ}
    (hg : IsPsiScale g a b) (hx : x ∈ Icc a b) :
    paramRightGFDCaputo K b g f x =
      -paramRightGFI K b g (fun u ↦ (deriv g u)⁻¹ * deriv f u) x := by
  rw [paramRightGFDCaputo_apply, paramRightGFI_apply,
    intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hx.2,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hpos : deriv g u ≠ 0 := (hg.deriv_pos u ⟨hx.1.trans hu.1.le, hu.2.le⟩).ne'
  field_simp [hpos]

end ParametricOperators

/-! ### Section 3.2: Special Cases of Parametric GF Operators -/

section SpecialCases

/-- Example A (left-sided): for $g = \mathrm{id}$, `paramLeftGFDRL` reduces to `leftGFDRL`. -/
theorem paramLeftGFDRL_id (K : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    paramLeftGFDRL K a id f x = leftGFDRL K a f x := by
  have hI : paramLeftGFI K a id f = leftGFI K a f := by
    ext y; simp [paramLeftGFI_apply, leftGFI_apply]
  rw [paramLeftGFDRL_apply, leftGFDRL_apply, hI, deriv_id, inv_one, one_mul]

/-- Example A (right-sided): for $g = \mathrm{id}$, `paramRightGFDRL` reduces to `rightGFDRL`. -/
theorem paramRightGFDRL_id (K : ℝ → ℝ) (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    paramRightGFDRL K b id f x = rightGFDRL K b f x := by
  have hI : paramRightGFI K b id f = rightGFI K b f := by
    ext y; simp [paramRightGFI_apply, rightGFI_apply]
  rw [paramRightGFDRL_apply, rightGFDRL_apply, hI, deriv_id, inv_one, neg_one_mul]

/-- Example B (integral bridge): for the power-law kernel $M(t) = h_\alpha(t)$ ($\lambda = 1$)
and $a \le x$, `paramLeftGFI` coincides with `MeasureTheory.psiRiemannLiouvilleIntegral`. -/
theorem paramLeftGFI_powerKernel_eq_psiRiemannLiouvilleIntegral {α a x : ℝ} (hax : a ≤ x)
    (g f : ℝ → ℝ) :
    paramLeftGFI (soninPowerKernel α 1) a g f x = psiRiemannLiouvilleIntegral g α a f x := by
  rw [paramLeftGFI_apply, psiRiemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hax,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  simp only [soninPowerKernel_apply, one_mul, smul_eq_mul]
  ring

/-- Example B (Caputo bridge): for $0 < \alpha < 1$, $K(t) = h_{1-\alpha}(t)$,
$g \in \mathrm{IsPsiScale}(a, b)$, and $x \in [a, b]$, `paramLeftGFDCaputo` coincides with
canonical `MeasureTheory.psiCaputoDeriv`. -/
theorem paramLeftGFDCaputo_powerKernel_eq_psiCaputoDeriv {α a b x : ℝ} {g f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hg : IsPsiScale g a b) (hx : x ∈ Icc a b) :
    paramLeftGFDCaputo (soninPowerKernel (1 - α) 1) a g f x = psiCaputoDeriv α a g f x := by
  rw [psiCaputoDeriv_of_mem_Ioo_zero_one hα0 hα1, paramLeftGFDCaputo_eq_paramLeftGFI hg hx,
    paramLeftGFI_powerKernel_eq_psiRiemannLiouvilleIntegral hx.1]
  refine psiRiemannLiouvilleIntegral_congr fun u _ ↦ ?_
  rw [psiDeriv_def, smul_eq_mul]

/-- Example C (Hadamard logarithmic scale): for $0 < a < b$, $g(x) = \ln(x / a)$ satisfies
`MeasureTheory.IsPsiScale`. -/
theorem isPsiScale_hadamardLog {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsPsiScale (fun x ↦ Real.log (x / a)) a b := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun x ↦ Real.log (x / a)) t⁻¹ t := fun t ht ↦ by
    have ht0 : 0 < t := ha.trans_le ht.1
    have h1 : HasDerivAt (fun x : ℝ ↦ x / a) (1 / a) t := (hasDerivAt_id t).div_const a
    have h2 : HasDerivAt (fun x ↦ Real.log (x / a)) ((1 / a) / (t / a)) t :=
      h1.log (div_pos ht0 ha).ne'
    have hEq : (1 / a) / (t / a) = t⁻¹ := by field_simp [ha.ne', ht0.ne']
    exact hEq ▸ h2
  refine IsPsiScale.of_hasDerivAt hab (fun t ht ↦ (hd t ht).differentiableAt) ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc a b) :=
      continuousOn_id.inv₀ fun t ht ↦ (ha.trans_le ht.1).ne'
    exact hc.congr fun t ht ↦ (hd t ht).deriv
  · intro t ht
    rw [(hd t ht).deriv]
    exact inv_pos.mpr (ha.trans_le ht.1)

/-- Example D (Erdélyi–Kober power scale): for $0 < a < b$ and $\sigma > 0$,
$g(x) = x^\sigma$ satisfies `MeasureTheory.IsPsiScale`. -/
theorem isPsiScale_erdelyiKoberPower {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) :
    IsPsiScale (fun x ↦ x ^ σ) a b := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun x : ℝ ↦ x ^ σ) (σ * t ^ (σ - 1)) t := fun t ht ↦ by
    have ht0 : 0 < t := ha.trans_le ht.1
    simpa using (hasDerivAt_id t).rpow_const (Or.inl ht0.ne')
  refine IsPsiScale.of_hasDerivAt hab (fun t ht ↦ (hd t ht).differentiableAt) ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ ↦ σ * t ^ (σ - 1)) (Icc a b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (ha.trans_le ht.1).ne')
    exact hc.congr fun t ht ↦ (hd t ht).deriv
  · intro t ht
    rw [(hd t ht).deriv]
    exact mul_pos hσ (Real.rpow_pos_of_pos (ha.trans_le ht.1) _)

end SpecialCases

end Papers.arxiv_2509_12218
