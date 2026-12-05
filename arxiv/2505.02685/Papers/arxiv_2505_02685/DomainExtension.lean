module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yumou Fei and Renato Ferreira Pinto Jr., "On the Spectral Expansion of Monotone Subsets of the
Hypercube", arXiv:2505.02685v2 (submitted 2026-07-03, updated 2026-07-07),
https://arxiv.org/abs/2505.02685. Original paper copyright (c) 2025-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2505_02685.Defs

/-!
# Domain Extension, Correlation Analysis, and Reverse Extension Bounds

Minimum-value domain extension $T[f] : \{0, 1\}^n \to \mathbb{R}$, decomposition of censored
Dirichlet energy into upward boundary energies, direct and reverse $L^2$ monotonicity-distance
comparisons under $T$, the three-function correlation bound, and the non-negative affine distance
$\tau(f, g)$ with its variance-correlation identity.

## Main declarations

- `extendByMin`, `cubeDensity_mul_censoredEnergy_eq_upwardEnergy_add`,
  `exists_monotone_subsetL2Norm_sub_sq_le`, `exists_monotone_subsetL2Norm_sub_le`: minimum-value
  extension $T[f]$, energy identity $\mu(A)\,\mathcal{E}_A(f) = \mathcal{E}^-(T[f]) +
  \mathcal{E}^-(T[-f])$, and forward distance-to-monotonicity comparison.
- `sq_max_subsetCorr_add_sq_max_subsetCorr_le`, `subsetAffineMonoDist`,
  `exists_subsetAffineMonoDist_eq`, `subsetAffineMonoDist_sq_eq`: three-function correlation
  inequality and non-negative affine distance $\tau(f, g)$.
- `distToMono_extendByMin_sq_le`, `rpow_neg_half_mul_distToMono_extendByMin_le`,
  `rpow_neg_half_mul_distToMono_extendByMin_le_subsetAffineMonoDist`,
  `distToMono_extendByMin_sq_le_subsetAffineMonoDist`: reverse monotonicity-distance bounds under
  $T[f]$.

## Source correspondence

- Section 3 of `main.tex` (`\label{sec:directed-to-undirected}`):
  - `\label{def:domain-extension}`: `extendByMin`.
  - `\label{prop:Undirected-A-to-directed-full}`:
    `cubeDensity_mul_censoredEnergy_eq_upwardEnergy_add`.
  - `\label{prop:dist-to-mono-under-extension}`:
    `exists_monotone_subsetL2Norm_sub_sq_le`, `exists_monotone_subsetL2Norm_sub_le`.
  - `\label{prop:trigonometry}`: `sq_max_subsetCorr_add_sq_max_subsetCorr_le`.
  - `\label{def:tau}`: `subsetAffineMonoDist`, `exists_subsetAffineMonoDist_eq`.
  - `\label{prop:tau-to-variance}`: `subsetAffineMonoDist_sq_eq`.
- Subsection 6.2 of `main.tex` (`\label{subsec:sec-3-reverse}`):
  - Reverse monotonicity-distance bound and `\label{cor:dist-to-mono-under-extension-reverse}`:
    `distToMono_extendByMin_sq_le`, `rpow_neg_half_mul_distToMono_extendByMin_le`,
    `rpow_neg_half_mul_distToMono_extendByMin_le_subsetAffineMonoDist`,
    `distToMono_extendByMin_sq_le_subsetAffineMonoDist`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02685

open BooleanFunction
open scoped BigOperators

noncomputable section

/-! ### Minimum-Value Domain Extension and Upward Energy Decomposition -/

section DomainExtension
variable {n : ℕ}

private lemma rpow_neg_half_sq {μ : ℝ} (hμ : 0 ≤ μ) : (μ ^ (-(1 / 2 : ℝ))) ^ 2 = μ⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hμ,
    show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

/-- Domain extension operator $T[f] : \{0, 1\}^n \to \mathbb{R}$ extending $f : A \to \mathbb{R}$
by $\min_{y \in A} f(y)$ outside $A$ (and $0$ when $A = \emptyset$). -/
noncomputable def extendByMin (A : Finset (Fin n → Bool)) (f : A → ℝ)
    (x : Fin n → Bool) : ℝ :=
  if hx : x ∈ A then f ⟨x, hx⟩
  else if hA : A.Nonempty then
    (Finset.univ : Finset A).inf' (Finset.univ_nonempty_iff.mpr hA.to_subtype) f
  else 0

lemma extendByMin_def (A : Finset (Fin n → Bool)) (f : A → ℝ) (x : Fin n → Bool) :
    extendByMin A f x =
      if hx : x ∈ A then f ⟨x, hx⟩
      else if hA : A.Nonempty then
        (Finset.univ : Finset A).inf' (Finset.univ_nonempty_iff.mpr hA.to_subtype) f
      else 0 := rfl

@[simp] lemma extendByMin_of_mem {A : Finset (Fin n → Bool)} (f : A → ℝ) {x : Fin n → Bool}
    (hx : x ∈ A) : extendByMin A f x = f ⟨x, hx⟩ := by simp [extendByMin_def, hx]

lemma extendByMin_of_notMem {A : Finset (Fin n → Bool)} (hA : A.Nonempty) (f : A → ℝ)
    {x : Fin n → Bool} (hx : x ∉ A) :
    extendByMin A f x =
      (Finset.univ : Finset A).inf' (Finset.univ_nonempty_iff.mpr hA.to_subtype) f := by
  simp [extendByMin_def, hx, hA]

lemma extendByMin_le_of_notMem_of_mem {A : Finset (Fin n → Bool)} (f : A → ℝ)
    {x y : Fin n → Bool} (hx : x ∉ A) (hy : y ∈ A) :
    extendByMin A f x ≤ extendByMin A f y := by
  rw [extendByMin_of_notMem ⟨y, hy⟩ f hx, extendByMin_of_mem f hy]
  exact Finset.inf'_le f (Finset.mem_univ ⟨y, hy⟩)

private lemma extendByMin_le_of_notMem {A : Finset (Fin n → Bool)} (f : A → ℝ)
    {x : Fin n → Bool} (hx : x ∉ A) (y : Fin n → Bool) :
    extendByMin A f x ≤ extendByMin A f y := by
  by_cases hy : y ∈ A
  · exact extendByMin_le_of_notMem_of_mem f hx hy
  · simp [extendByMin_def, hx, hy]

private lemma setCoord_false_true_eq_of_eq_false {i : Fin n} {x : Fin n → Bool}
    (hxi : x i = false) :
    setCoord i false x = x ∧ setCoord i true x = flipCoord i x :=
  ⟨by rw [← hxi, setCoord_eq_self], by rw [← setCoord_not_self, hxi]; rfl⟩

private lemma setCoord_false_true_eq_of_eq_true {i : Fin n} {x : Fin n → Bool}
    (hxi : x i = true) :
    setCoord i true x = x ∧ setCoord i false x = flipCoord i x :=
  ⟨by rw [← hxi, setCoord_eq_self], by rw [← setCoord_not_self, hxi]; rfl⟩

/-- Decomposition of the censored Dirichlet energy on an upper set $A \subseteq \{0, 1\}^n$ into
the upward boundary energies of $T[f]$ and $T[-f]$:
$\mu(A)\,\mathcal{E}_A(f) = \mathcal{E}^-(T[f]) + \mathcal{E}^-(T[-f])$. -/
theorem cubeDensity_mul_censoredEnergy_eq_upwardEnergy_add
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool))) (f : A → ℝ) :
    cubeDensity A * censoredEnergy A f =
      upwardEnergy (extendByMin A f) + upwardEnergy (extendByMin A (-f)) := by
  let T₁ := extendByMin A f
  let T₂ := extendByMin A (-f)
  let F : (Fin n → Bool) → ℝ := fun x ↦
    ∑ i : Fin n, (min 0 (T₁ (setCoord i true x) - T₁ (setCoord i false x)) ^ 2 +
      min 0 (T₂ (setCoord i true x) - T₂ (setCoord i false x)) ^ 2)
  have hup : upwardEnergy T₁ + upwardEnergy T₂ = (1 / 4 : ℝ) * cubeExpect F := by
    rw [upwardEnergy_def, upwardEnergy_def, ← mul_add, ← cubeExpect_add]
    congr 2; funext x; exact (Finset.sum_add_distrib).symm
  have hterm_out : ∀ x ∉ A, F x = 0 := fun x hx ↦ by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hx₀ : setCoord i false x ∉ A := fun hmem ↦ by
      cases hxi : x i
      · rw [(setCoord_false_true_eq_of_eq_false hxi).1] at hmem; exact hx hmem
      · have hx₁ := hmono (setCoord_false_le_setCoord_true i x) hmem
        rw [(setCoord_false_true_eq_of_eq_true hxi).1] at hx₁; exact hx hx₁
    rw [min_eq_left (sub_nonneg.mpr (extendByMin_le_of_notMem f hx₀ _)),
      min_eq_left (sub_nonneg.mpr (extendByMin_le_of_notMem (-f) hx₀ _))]; norm_num
  have hterm_in : ∀ x : A, F x.1 =
      ∑ i : Fin n, if h : flipCoord i x.1 ∈ A then (f x - f ⟨flipCoord i x.1, h⟩) ^ 2 else 0 := by
    intro x; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hflip
    · have hx₀ : setCoord i false x.1 ∈ A := by
        cases hxi : x.1 i
        · rw [(setCoord_false_true_eq_of_eq_false hxi).1]; exact x.2
        · rw [(setCoord_false_true_eq_of_eq_true hxi).2]; exact hflip
      have hx₁ : setCoord i true x.1 ∈ A := hmono (setCoord_false_le_setCoord_true i x.1) hx₀
      have hmin_sq : ∀ d : ℝ, min 0 d ^ 2 + min 0 (-d) ^ 2 = d ^ 2 := fun d ↦ by
        rcases le_total 0 d with hd | hd
        · rw [min_eq_left hd, min_eq_right (neg_nonpos.mpr hd)]; ring
        · rw [min_eq_right hd, min_eq_left (neg_nonneg.mpr hd)]; ring
      have hd₂ : T₂ (setCoord i true x.1) - T₂ (setCoord i false x.1) =
          -(T₁ (setCoord i true x.1) - T₁ (setCoord i false x.1)) := by
        simp only [T₁, T₂, extendByMin_of_mem _ hx₀, extendByMin_of_mem _ hx₁, Pi.neg_apply]; ring
      rw [hd₂, hmin_sq]
      cases hxi : x.1 i
      · obtain ⟨heq₀, heq₁⟩ := setCoord_false_true_eq_of_eq_false hxi
        simp only [T₁, heq₀, heq₁, extendByMin_of_mem _ x.2, extendByMin_of_mem _ hflip]; ring
      · obtain ⟨heq₁, heq₀⟩ := setCoord_false_true_eq_of_eq_true hxi
        simp only [T₁, heq₀, heq₁, extendByMin_of_mem _ x.2, extendByMin_of_mem _ hflip]
    · have hx₀ : setCoord i false x.1 ∉ A := fun hmem ↦ by
        have hx₁ := hmono (setCoord_false_le_setCoord_true i x.1) hmem
        cases hxi : x.1 i
        · rw [(setCoord_false_true_eq_of_eq_false hxi).2] at hx₁; exact hflip hx₁
        · rw [(setCoord_false_true_eq_of_eq_true hxi).2] at hmem; exact hflip hmem
      rw [min_eq_left (sub_nonneg.mpr (extendByMin_le_of_notMem f hx₀ _)),
        min_eq_left (sub_nonneg.mpr (extendByMin_le_of_notMem (-f) hx₀ _))]; norm_num
  rw [hup, cubeExpect_eq_cubeDensity_mul_subsetExpect_of_eq_zero A hterm_out,
    show (fun x : A ↦ F x.1) = _ from funext hterm_in, censoredEnergy_def]; ring

/-- Squared monotonicity-distance bound under `extendByMin`: for any nonempty
$A \subseteq \{0, 1\}^n$ and $f : A \to \mathbb{R}$, there exists a monotone function
$g : A \to \mathbb{R}$ with $\|f - g\|_{L^2(A)}^2 \le \mu(A)^{-1}\,
\mathrm{dist}_2^{\mathrm{mono}}(T[f])^2$. -/
theorem exists_monotone_subsetL2Norm_sub_sq_le {A : Finset (Fin n → Bool)}
    (hA : A.Nonempty) (f : A → ℝ) :
    ∃ g : A → ℝ, Monotone g ∧
      subsetL2Norm A (f - g) ^ 2 ≤ (cubeDensity A)⁻¹ * distToMono (extendByMin A f) ^ 2 := by
  obtain ⟨G, hG_mono, hG_eq⟩ := exists_monotone_eq_distToMono (extendByMin A f)
  let g : A → ℝ := fun x ↦ G x.1
  refine ⟨g, fun _ _ hxy ↦ hG_mono hxy, ?_⟩
  have hμ : 0 < cubeDensity A := cubeDensity_pos_iff.mpr hA
  have hsq : distToMono (extendByMin A f) ^ 2 =
      cubeExpect (fun x ↦ (extendByMin A f x - G x) ^ 2) := by
    rw [← hG_eq, Real.sq_sqrt (cubeExpect_nonneg fun _ ↦ sq_nonneg _)]
  have hle := cubeDensity_mul_subsetExpect_le_cubeExpect A
    (F := fun x ↦ (extendByMin A f x - G x) ^ 2) (fun _ ↦ sq_nonneg _)
  have heq : subsetExpect A (fun x ↦ (extendByMin A f x.1 - G x.1) ^ 2) =
      subsetL2Norm A (f - g) ^ 2 := by
    rw [subsetL2Norm_sq]; congr 1; funext x; simp [g]
  rw [heq, ← hsq] at hle
  exact (le_inv_mul_iff₀ hμ).mpr hle

/-- Monotonicity-distance bound under `extendByMin`: for any nonempty
$A \subseteq \{0, 1\}^n$ and $f : A \to \mathbb{R}$, there exists a monotone function
$g : A \to \mathbb{R}$ with $\|f - g\|_{L^2(A)} \le \mu(A)^{-1/2}\,
\mathrm{dist}_2^{\mathrm{mono}}(T[f])$. -/
theorem exists_monotone_subsetL2Norm_sub_le {A : Finset (Fin n → Bool)}
    (hA : A.Nonempty) (f : A → ℝ) :
    ∃ g : A → ℝ, Monotone g ∧
      subsetL2Norm A (f - g) ≤ cubeDensity A ^ (-(1 / 2 : ℝ)) * distToMono (extendByMin A f) := by
  obtain ⟨g, hg_mono, hg_sq⟩ := exists_monotone_subsetL2Norm_sub_sq_le hA f
  refine ⟨g, hg_mono, ?_⟩
  have hRHS_nonneg : 0 ≤ cubeDensity A ^ (-(1 / 2 : ℝ)) * distToMono (extendByMin A f) :=
    mul_nonneg (Real.rpow_nonneg (cubeDensity_nonneg A) _) (distToMono_nonneg _)
  have hsq : subsetL2Norm A (f - g) ^ 2 ≤
      (cubeDensity A ^ (-(1 / 2 : ℝ)) * distToMono (extendByMin A f)) ^ 2 := by
    rwa [mul_pow, rpow_neg_half_sq (cubeDensity_nonneg A)]
  exact (abs_le_of_sq_le_sq' hsq hRHS_nonneg).2

end DomainExtension

/-! ### Three-Function Correlation Bound and Non-Negative Affine Distance -/

section CorrelationAndAffineDist
variable {α : Type*}

/-- Three-function correlation inequality: for any three non-constant functions $f, g, h : A \to
\mathbb{R}$ on a nonempty subset $A$,
$\max\{0, \rho(f, g)\}^2 + \max\{0, \rho(f, h)\}^2 \le 1 + \max\{0, \rho(g, h)\}$. -/
theorem sq_max_subsetCorr_add_sq_max_subsetCorr_le {A : Finset α} (hA : A.Nonempty)
    {f g h : A → ℝ} (hf : ¬ IsConstOnSubset f)
    (hg : ¬ IsConstOnSubset g) (hh : ¬ IsConstOnSubset h) :
    max 0 (subsetCorr A f g) ^ 2 + max 0 (subsetCorr A f h) ^ 2 ≤
      1 + max 0 (subsetCorr A g h) := by
  let x := subsetCorr A f g
  let y := subsetCorr A f h
  let z := subsetCorr A g h
  change max 0 x ^ 2 + max 0 y ^ 2 ≤ 1 + max 0 z
  have hcorr_sq : ∀ u v : A → ℝ, subsetCorr A u v ^ 2 ≤ 1 := fun u v ↦ by
    simpa only [sq_abs, one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_subsetCorr_le_one A u v) 2
  have hx1 : x ^ 2 ≤ 1 := hcorr_sq f g
  have hy1 : y ^ 2 ≤ 1 := hcorr_sq f h
  have hz1 : z ^ 2 ≤ 1 := hcorr_sq g h
  have hmax_sq_le_one : ∀ u : ℝ, u ^ 2 ≤ 1 → max 0 u ^ 2 ≤ 1 := fun u hu ↦ by
    rcases le_total u 0 with hu0 | hu0
    · rw [max_eq_left hu0]; norm_num
    · rwa [max_eq_right hu0]
  rcases le_or_gt x 0 with hx0 | hx_pos
  · rw [max_eq_left hx0]; linarith [hmax_sq_le_one y hy1, le_max_left 0 z]
  rcases le_or_gt y 0 with hy0 | hy_pos
  · rw [max_eq_left hy0]; linarith [hmax_sq_le_one x hx1, le_max_left 0 z]
  rw [max_eq_right hx_pos.le, max_eq_right hy_pos.le]
  have hvf : 0 < subsetVar A f := (subsetVar_pos_iff_not_isConstOnSubset hA).mpr hf
  have hvg : 0 < subsetVar A g := (subsetVar_pos_iff_not_isConstOnSubset hA).mpr hg
  have hvh : 0 < subsetVar A h := (subsetVar_pos_iff_not_isConstOnSubset hA).mpr hh
  let sf := Real.sqrt (subsetVar A f)
  let sg := Real.sqrt (subsetVar A g)
  let sh := Real.sqrt (subsetVar A h)
  obtain ⟨f', g', h', hvf', hvg', hvh', hcov_fg, hcov_fh, hcov_gh⟩ :
      ∃ f' g' h' : A → ℝ, subsetVar A f' = 1 ∧ subsetVar A g' = 1 ∧ subsetVar A h' = 1 ∧
        subsetCov A f' g' = x ∧ subsetCov A f' h' = y ∧ subsetCov A g' h' = z := by
    refine ⟨fun u ↦ sf⁻¹ * f u, fun u ↦ sg⁻¹ * g u, fun u ↦ sh⁻¹ * h u, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [subsetVar_smul, inv_pow, Real.sq_sqrt hvf.le, inv_mul_cancel₀ hvf.ne']
    · rw [subsetVar_smul, inv_pow, Real.sq_sqrt hvg.le, inv_mul_cancel₀ hvg.ne']
    · rw [subsetVar_smul, inv_pow, Real.sq_sqrt hvh.le, inv_mul_cancel₀ hvh.ne']
    · rw [subsetCov_smul_left, subsetCov_smul_right]; dsimp [x, sf, sg]
      rw [subsetCorr_def, Real.sqrt_mul hvf.le, div_eq_inv_mul, mul_inv]; ring
    · rw [subsetCov_smul_left, subsetCov_smul_right]; dsimp [y, sf, sh]
      rw [subsetCorr_def, Real.sqrt_mul hvf.le, div_eq_inv_mul, mul_inv]; ring
    · rw [subsetCov_smul_left, subsetCov_smul_right]; dsimp [z, sg, sh]
      rw [subsetCorr_def, Real.sqrt_mul hvg.le, div_eq_inv_mul, mul_inv]; ring
  have hcs_sum : (x + y) ^ 2 ≤ 2 + 2 * z := by
    have hcs := subsetCov_sq_le A f' (fun u ↦ g' u + h' u)
    rw [subsetCov_add_right, hcov_fg, hcov_fh, ← subsetVar_def, ← subsetVar_def, hvf',
      subsetVar_add, hvg', hvh', hcov_gh] at hcs
    linarith
  rcases eq_or_lt_of_le hz1 with hz_eq1 | hz_lt1
  · rcases sq_eq_one_iff.mp hz_eq1 with hz1_pos | hz1_neg
    · rw [hz1_pos, max_eq_right zero_le_one]; linarith
    · rw [hz1_neg] at hcs_sum; linarith [sq_pos_of_pos (add_pos hx_pos hy_pos)]
  · have hquad : 0 ≤ (1 - z ^ 2) * (1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2) := by
      let a := 1 - z ^ 2
      let b := y * z - x
      let c := x * z - y
      have hnn := subsetVar_nonneg A (fun u ↦ (a * f' u + b * g' u) + c * h' u)
      rw [subsetVar_add, subsetVar_add, subsetCov_add_left, subsetVar_smul, subsetVar_smul,
        subsetVar_smul, subsetCov_smul_left, subsetCov_smul_right, subsetCov_smul_left,
        subsetCov_smul_right, subsetCov_smul_left, subsetCov_smul_right, hvf', hvg', hvh',
        hcov_fg, hcov_fh, hcov_gh] at hnn
      exact hnn.trans_eq (by dsimp [a, b, c]; ring)
    have hdet : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 + 2 * x * y * z := by
      have hinner := (mul_nonneg_iff_of_pos_left (sub_pos.mpr hz_lt1)).mp hquad
      linarith
    rcases le_or_gt z 0 with hz0 | hz_pos
    · rw [max_eq_left hz0]
      have hxyz : (x * y) * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hx_pos hy_pos).le hz0
      linarith [sq_nonneg z]
    · rw [max_eq_right hz_pos.le]
      have hxy_le : 4 * x * y ≤ (x + y) ^ 2 := by
        linarith [sq_nonneg (x - y), show (x + y) ^ 2 - 4 * x * y = (x - y) ^ 2 by ring]
      have h2xy : 2 * x * y ≤ 1 + z := by linarith
      have h2xyz : (2 * x * y) * z ≤ (1 + z) * z := mul_le_mul_of_nonneg_right h2xy hz_pos.le
      linarith

/-- Non-negative affine $L^2$ distance
$\tau(f, g) := \inf_{a \ge 0,\, b \in \mathbb{R}} \|f - (ag + b)\|_{L^2(A)}$ on a finite subset
$A$. -/
noncomputable def subsetAffineMonoDist (A : Finset α) (f g : A → ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ subsetL2Norm A (fun x ↦ f x - (p.1 * g x + p.2))) ''
    {p : ℝ × ℝ | 0 ≤ p.1})

lemma subsetAffineMonoDist_def (A : Finset α) (f g : A → ℝ) :
    subsetAffineMonoDist A f g =
      sInf ((fun p : ℝ × ℝ ↦ subsetL2Norm A (fun x ↦ f x - (p.1 * g x + p.2))) ''
        {p : ℝ × ℝ | 0 ≤ p.1}) := rfl

lemma subsetAffineMonoDist_nonneg (A : Finset α) (f g : A → ℝ) :
    0 ≤ subsetAffineMonoDist A f g := by
  rw [subsetAffineMonoDist_def]
  refine Real.sInf_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact subsetL2Norm_nonneg A _

/-- Every non-negative affine combination $ag + b$ ($a \ge 0$) upper-bounds
`subsetAffineMonoDist`. -/
theorem subsetAffineMonoDist_le (A : Finset α) (f g : A → ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    subsetAffineMonoDist A f g ≤ subsetL2Norm A (fun x ↦ f x - (a * g x + b)) := by
  rw [subsetAffineMonoDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact subsetL2Norm_nonneg A _⟩ ⟨(a, b), ha, rfl⟩

lemma subsetAffineMonoDist_le_subsetL2Norm_sub (A : Finset α) (f g : A → ℝ) :
    subsetAffineMonoDist A f g ≤ subsetL2Norm A (f - g) := by
  rw [show (f - g : A → ℝ) = fun x ↦ f x - (1 * g x + 0) by ext x; simp]
  exact subsetAffineMonoDist_le A f g zero_le_one 0

lemma subsetAffineMonoDist_le_of_isConstOnSubset (A : Finset α) (f g : A → ℝ) {g₀ : A → ℝ}
    (hg₀ : IsConstOnSubset g₀) :
    subsetAffineMonoDist A f g ≤ subsetL2Norm A (f - g₀) := by
  rcases hg₀ with ⟨b, hb⟩
  rw [show (f - g₀ : A → ℝ) = fun x ↦ f x - (0 * g x + b) by ext x; simp [hb x]]
  exact subsetAffineMonoDist_le A f g le_rfl b

/-- Attainment of `subsetAffineMonoDist`: there exist $a \ge 0$ and
$b \in \mathbb{R}$ achieving $\|f - (ag + b)\|_{L^2(A)} = \tau(f, g)$. -/
theorem exists_subsetAffineMonoDist_eq (A : Finset α) (f g : A → ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧
      subsetL2Norm A (fun x ↦ f x - (a * g x + b)) = subsetAffineMonoDist A f g := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · refine ⟨0, 0, le_rfl, le_antisymm ?_ (subsetAffineMonoDist_le ∅ f g le_rfl 0)⟩
    have h0 : subsetL2Norm ∅ (fun x ↦ f x - (0 * g x + 0)) = 0 := by
      simp [subsetL2Norm_def, subsetExpect_def]
    rw [h0]; exact subsetAffineMonoDist_nonneg ∅ f g
  · let a₀ : ℝ :=
      if 0 < subsetVar A g ∧ 0 < subsetCov A f g then subsetCov A f g / subsetVar A g else 0
    let b₀ : ℝ := subsetExpect A (fun x ↦ f x - a₀ * g x)
    have ha₀ : 0 ≤ a₀ := by
      dsimp [a₀]; split_ifs with h <;> [exact div_nonneg h.2.le h.1.le; exact le_rfl]
    refine ⟨a₀, b₀, ha₀, le_antisymm ?_ (subsetAffineMonoDist_le A f g ha₀ b₀)⟩
    rw [subsetAffineMonoDist_def]
    refine le_csInf ⟨_, ((0 : ℝ), (0 : ℝ)), show (0 : ℝ) ≤ 0 from le_rfl, rfl⟩ ?_
    rintro _ ⟨⟨a, b⟩, ha, rfl⟩
    have hnorm_ge : ∀ c d : ℝ,
        subsetVar A (fun x ↦ f x - c * g x) ≤
          subsetL2Norm A (fun x ↦ f x - (c * g x + d)) ^ 2 := fun c d ↦ by
      simpa only [sub_sub] using subsetVar_le_subsetL2Norm_sub_sq hA (fun x ↦ f x - c * g x) d
    have hnorm_eq :
        subsetL2Norm A (fun x ↦ f x - (a₀ * g x + b₀)) ^ 2 =
          subsetVar A (fun x ↦ f x - a₀ * g x) := by
      simpa only [sub_sub, b₀] using subsetL2Norm_sub_subsetExpect_sq A (fun x ↦ f x - a₀ * g x)
    have hvar_expand : ∀ c : ℝ, subsetVar A (fun x ↦ f x - c * g x) =
        c ^ 2 * subsetVar A g - 2 * c * subsetCov A f g + subsetVar A f := fun c ↦ by
      rw [subsetVar_sub, subsetCov_smul_right, subsetVar_smul]; ring
    have hvar_le : subsetVar A (fun x ↦ f x - a₀ * g x) ≤
        subsetVar A (fun x ↦ f x - a * g x) := by
      rw [hvar_expand, hvar_expand]; dsimp [a₀]
      split_ifs with h
      · obtain ⟨hvg, _⟩ := h
        have hdiff : a ^ 2 * subsetVar A g - 2 * a * subsetCov A f g -
            ((subsetCov A f g / subsetVar A g) ^ 2 * subsetVar A g -
              2 * (subsetCov A f g / subsetVar A g) * subsetCov A f g) =
            subsetVar A g * (a - subsetCov A f g / subsetVar A g) ^ 2 := by
          field_simp [hvg.ne']; ring
        linarith [mul_nonneg hvg.le (sq_nonneg (a - subsetCov A f g / subsetVar A g))]
      · rcases eq_or_lt_of_le (subsetVar_nonneg A g) with hvg0 | hvg_pos
        · have hcov0 : subsetCov A f g = 0 := by
            have hcs := subsetCov_sq_le A f g
            rw [← subsetVar_def, ← subsetVar_def, ← hvg0, mul_zero] at hcs
            exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
          rw [← hvg0, hcov0]; ring_nf; exact le_rfl
        · have hcov_le : subsetCov A f g ≤ 0 := by
            by_contra! hcov_pos; exact h ⟨hvg_pos, hcov_pos⟩
          linarith [mul_nonneg (sq_nonneg a) hvg_pos.le, mul_nonpos_of_nonneg_of_nonpos ha hcov_le]
    have hsq_le : subsetL2Norm A (fun x ↦ f x - (a₀ * g x + b₀)) ^ 2 ≤
        subsetL2Norm A (fun x ↦ f x - (a * g x + b)) ^ 2 :=
      hnorm_eq.le.trans (hvar_le.trans (hnorm_ge a b))
    exact (abs_le_of_sq_le_sq' hsq_le (subsetL2Norm_nonneg A _)).2

/-- Variance-correlation identity for `subsetAffineMonoDist`: on a nonempty subset
$A$, for any $f : A \to \mathbb{R}$ and non-constant $g : A \to \mathbb{R}$,
$\tau(f, g)^2 = (1 - \max\{0, \rho(f, g)\}^2)\,\mathrm{Var}_A[f]$. -/
theorem subsetAffineMonoDist_sq_eq {A : Finset α} (hA : A.Nonempty) (f : A → ℝ) {g : A → ℝ}
    (hg : ¬ IsConstOnSubset g) :
    subsetAffineMonoDist A f g ^ 2 = (1 - max 0 (subsetCorr A f g) ^ 2) * subsetVar A f := by
  have hvg : 0 < subsetVar A g := (subsetVar_pos_iff_not_isConstOnSubset hA).mpr hg
  obtain ⟨a, b, ha, hab⟩ := exists_subsetAffineMonoDist_eq A f g
  have hvar_expand : ∀ c : ℝ, subsetVar A (fun x ↦ f x - c * g x) =
      c ^ 2 * subsetVar A g - 2 * c * subsetCov A f g + subsetVar A f := fun c ↦ by
    rw [subsetVar_sub, subsetCov_smul_right, subsetVar_smul]; ring
  rcases le_or_gt (subsetCov A f g) 0 with hcov_le | hcov_pos
  · have hcorr_le : subsetCorr A f g ≤ 0 := by
      rw [subsetCorr_def]; exact div_nonpos_of_nonpos_of_nonneg hcov_le (Real.sqrt_nonneg _)
    rw [max_eq_left hcorr_le]; ring_nf
    refine le_antisymm ?_ ?_
    · have hle := subsetAffineMonoDist_le A f g le_rfl (subsetExpect A f)
      have hsq := pow_le_pow_left₀ (subsetAffineMonoDist_nonneg A f g) hle 2
      simpa only [zero_mul, zero_add, subsetL2Norm_sub_subsetExpect_sq] using hsq
    · rw [← hab]
      have h1 : subsetVar A (fun x ↦ f x - a * g x) ≤
          subsetL2Norm A (fun x ↦ f x - (a * g x + b)) ^ 2 := by
        simpa only [sub_sub] using subsetVar_le_subsetL2Norm_sub_sq hA (fun x ↦ f x - a * g x) b
      rw [hvar_expand] at h1
      linarith [mul_nonneg (sq_nonneg a) hvg.le, mul_nonpos_of_nonneg_of_nonpos ha hcov_le]
  · have hvf : 0 < subsetVar A f := by
      by_contra! hvf_le
      have hvf0 : subsetVar A f = 0 := le_antisymm hvf_le (subsetVar_nonneg A f)
      have hcs := subsetCov_sq_le A f g
      rw [← subsetVar_def, ← subsetVar_def, hvf0, zero_mul] at hcs
      linarith [sq_pos_of_pos hcov_pos]
    have hcorr_pos : 0 < subsetCorr A f g := by
      rw [subsetCorr_def]; exact div_pos hcov_pos (Real.sqrt_pos.mpr (mul_pos hvf hvg))
    rw [max_eq_right hcorr_pos.le]
    have htarget : (1 - subsetCorr A f g ^ 2) * subsetVar A f =
        subsetVar A f - subsetCov A f g ^ 2 / subsetVar A g := by
      rw [subsetCorr_def, div_pow, Real.sq_sqrt (mul_nonneg hvf.le hvg.le)]
      field_simp [hvf.ne', hvg.ne']
    rw [htarget]
    let a₀ := subsetCov A f g / subsetVar A g
    have ha₀ : 0 ≤ a₀ := div_nonneg hcov_pos.le hvg.le
    refine le_antisymm ?_ ?_
    · have hle := subsetAffineMonoDist_le A f g ha₀ (subsetExpect A (fun x ↦ f x - a₀ * g x))
      have hsq := pow_le_pow_left₀ (subsetAffineMonoDist_nonneg A f g) hle 2
      have heq :
          subsetL2Norm A (fun x ↦ f x - (a₀ * g x + subsetExpect A (fun y ↦ f y - a₀ * g y))) ^ 2 =
            subsetVar A f - subsetCov A f g ^ 2 / subsetVar A g := by
        have hv := subsetL2Norm_sub_subsetExpect_sq A (fun x ↦ f x - a₀ * g x)
        simp only [sub_sub] at hv
        rw [hv, hvar_expand]; dsimp [a₀]; field_simp [hvg.ne']; ring
      exact hsq.trans_eq heq
    · rw [← hab]
      have h1 : subsetVar A (fun x ↦ f x - a * g x) ≤
          subsetL2Norm A (fun x ↦ f x - (a * g x + b)) ^ 2 := by
        simpa only [sub_sub] using subsetVar_le_subsetL2Norm_sub_sq hA (fun x ↦ f x - a * g x) b
      rw [hvar_expand] at h1
      have hcomp : a ^ 2 * subsetVar A g - 2 * a * subsetCov A f g + subsetVar A f -
          (subsetVar A f - subsetCov A f g ^ 2 / subsetVar A g) =
          subsetVar A g * (a - subsetCov A f g / subsetVar A g) ^ 2 := by
        field_simp [hvg.ne']; ring
      linarith [mul_nonneg hvg.le (sq_nonneg (a - subsetCov A f g / subsetVar A g))]

end CorrelationAndAffineDist

/-! ### Reverse Monotonicity-Distance Bounds Under Domain Extension -/

section ReverseExtension
variable {n : ℕ}

/-- Squared reverse monotonicity-distance bound under `extendByMin`: on any
nonempty upper set $A \subseteq \{0, 1\}^n$, for every $f : A \to \mathbb{R}$ and monotone
$g : A \to \mathbb{R}$,
$\mathrm{dist}_2^{\mathrm{mono}}(T[f])^2 \le \mu(A)\,\|f - g\|_{L^2(A)}^2$. -/
theorem distToMono_extendByMin_sq_le {A : Finset (Fin n → Bool)}
    (hmono : IsUpperSet (A : Set (Fin n → Bool))) (hA : A.Nonempty)
    (f : A → ℝ) {g : A → ℝ} (hg : Monotone g) :
    distToMono (extendByMin A f) ^ 2 ≤ cubeDensity A * subsetL2Norm A (f - g) ^ 2 := by
  let m : ℝ := (Finset.univ : Finset A).inf' (Finset.univ_nonempty_iff.mpr hA.to_subtype) f
  let G : (Fin n → Bool) → ℝ := fun x ↦ if hx : x ∈ A then max (g ⟨x, hx⟩) m else m
  have hG_mono : Monotone G := fun x y hxy ↦ by
    dsimp [G]
    split_ifs with hx hy hy
    · exact max_le_max_right m (hg hxy)
    · exact absurd (hmono hxy hx) hy
    · exact le_max_right _ _
    · exact le_rfl
  have hsq : distToMono (extendByMin A f) ^ 2 ≤
      cubeExpect (fun x ↦ (extendByMin A f x - G x) ^ 2) := by
    have hpow := pow_le_pow_left₀ (distToMono_nonneg (extendByMin A f))
      (distToMono_le_of_monotone (extendByMin A f) hG_mono) 2
    rwa [Real.sq_sqrt (cubeExpect_nonneg fun _ ↦ sq_nonneg _)] at hpow
  have hout : ∀ x ∉ A, (extendByMin A f x - G x) ^ 2 = 0 := fun x hx ↦ by
    simp [G, hx, extendByMin_of_notMem hA f hx, m]
  rw [cubeExpect_eq_cubeDensity_mul_subsetExpect_of_eq_zero A hout] at hsq
  refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (cubeDensity_nonneg A))
  rw [subsetL2Norm_sq]
  refine subsetExpect_mono fun x ↦ ?_
  have hm_le : m ≤ f x := Finset.inf'_le f (Finset.mem_univ x)
  simp only [G, x.2, ↓reduceDIte, extendByMin_of_mem f x.2, Pi.sub_apply]
  rcases le_total m (g x) with hmg | hgm
  · rw [max_eq_left hmg]
  · rw [max_eq_right hgm]
    have hdiff : (f x - g x) ^ 2 - (f x - m) ^ 2 =
        (m - g x) * ((f x - g x) + (f x - m)) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hgm) (by linarith : 0 ≤ (f x - g x) + (f x - m))]

/-- Reverse monotonicity-distance bound under `extendByMin`: on any nonempty upper
set $A \subseteq \{0, 1\}^n$, for every $f : A \to \mathbb{R}$ and monotone $g : A \to \mathbb{R}$,
$\mu(A)^{-1/2}\,\mathrm{dist}_2^{\mathrm{mono}}(T[f]) \le \|f - g\|_{L^2(A)}$. -/
theorem rpow_neg_half_mul_distToMono_extendByMin_le {A : Finset (Fin n → Bool)}
    (hmono : IsUpperSet (A : Set (Fin n → Bool))) (hA : A.Nonempty)
    (f : A → ℝ) {g : A → ℝ} (hg : Monotone g) :
    cubeDensity A ^ (-(1 / 2 : ℝ)) * distToMono (extendByMin A f) ≤ subsetL2Norm A (f - g) := by
  have hμ : 0 < cubeDensity A := cubeDensity_pos_iff.mpr hA
  have hsq : (cubeDensity A ^ (-(1 / 2 : ℝ)) * distToMono (extendByMin A f)) ^ 2 ≤
      subsetL2Norm A (f - g) ^ 2 := by
    rw [mul_pow, rpow_neg_half_sq hμ.le]
    exact (inv_mul_le_iff₀ hμ).mpr (distToMono_extendByMin_sq_le hmono hA f hg)
  exact (abs_le_of_sq_le_sq' hsq (subsetL2Norm_nonneg A (f - g))).2

/-- Reverse monotonicity-distance bound against `subsetAffineMonoDist`: on any
nonempty upper set $A \subseteq \{0, 1\}^n$, for every $f : A \to \mathbb{R}$ and monotone
$g : A \to \mathbb{R}$,
$\mu(A)^{-1/2}\,\mathrm{dist}_2^{\mathrm{mono}}(T[f]) \le \tau(f, g)$. -/
theorem rpow_neg_half_mul_distToMono_extendByMin_le_subsetAffineMonoDist
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA : A.Nonempty) (f : A → ℝ) {g : A → ℝ} (hg : Monotone g) :
    cubeDensity A ^ (-(1 / 2 : ℝ)) * distToMono (extendByMin A f) ≤
      subsetAffineMonoDist A f g := by
  rw [subsetAffineMonoDist_def]
  refine le_csInf ⟨_, ((0 : ℝ), (0 : ℝ)), show (0 : ℝ) ≤ 0 from le_rfl, rfl⟩ ?_
  rintro _ ⟨⟨a, b⟩, ha, rfl⟩
  have hgab_mono : Monotone (fun x : A ↦ a * g x + b) :=
    fun _ _ hxy ↦ add_le_add_left (mul_le_mul_of_nonneg_left (hg hxy) ha) b
  exact rpow_neg_half_mul_distToMono_extendByMin_le hmono hA f hgab_mono

/-- Squared reverse monotonicity-distance bound against `subsetAffineMonoDist`: on
any nonempty upper set $A \subseteq \{0, 1\}^n$, for every $f : A \to \mathbb{R}$ and monotone
$g : A \to \mathbb{R}$,
$\mathrm{dist}_2^{\mathrm{mono}}(T[f])^2 \le \mu(A)\,\tau(f, g)^2$. -/
theorem distToMono_extendByMin_sq_le_subsetAffineMonoDist
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA : A.Nonempty) (f : A → ℝ) {g : A → ℝ} (hg : Monotone g) :
    distToMono (extendByMin A f) ^ 2 ≤ cubeDensity A * subsetAffineMonoDist A f g ^ 2 := by
  have hμ : 0 < cubeDensity A := cubeDensity_pos_iff.mpr hA
  have hle := rpow_neg_half_mul_distToMono_extendByMin_le_subsetAffineMonoDist hmono hA f hg
  have hLHS_nn : 0 ≤ cubeDensity A ^ (-(1 / 2 : ℝ)) * distToMono (extendByMin A f) :=
    mul_nonneg (Real.rpow_nonneg hμ.le _) (distToMono_nonneg _)
  have hsq := pow_le_pow_left₀ hLHS_nn hle 2
  rw [mul_pow, rpow_neg_half_sq hμ.le] at hsq
  exact (inv_mul_le_iff₀ hμ).mp hsq

end ReverseExtension

end

end Papers.arxiv_2505_02685
