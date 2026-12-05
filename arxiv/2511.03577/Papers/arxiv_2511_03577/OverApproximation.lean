module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Antoine Girard, Thiago
   Alves Lima, "Exploiting Over-Approximation Errors as Preview Information for Nonlinear
   Control", arXiv:2511.03577, https://arxiv.org/abs/2511.03577. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03577.Defs
public import Mathlib.Analysis.Matrix.Normed

/-!
# Computing Linear Over-Approximations via Dataset Dispersion

Axis-aligned error boxes, dataset dispersion bounds on $\mathcal{X} \times \mathcal{U}$,
Lipschitz-based sample-to-domain box inflation guaranteeing global error inclusion, and
componentwise Lipschitz over-approximation bounds for linear models and forward-Euler
discretizations.

## Main declarations

* `Papers.«arxiv-2511.03577».axisAlignedBox`: Axis-aligned hyperrectangle
  $\prod_{i=1}^{n_x} [\underline{\epsilon}_i, \overline{\epsilon}_i]$.
* `Papers.«arxiv-2511.03577».axisAlignedBox_convex`: Convexity of axis-aligned error boxes.
* `Papers.«arxiv-2511.03577».axisAlignedBox_isCompact`: Compactness of axis-aligned error boxes.
* `Papers.«arxiv-2511.03577».axisAlignedBox_nonempty_iff`: Nonemptiness characterization of
  axis-aligned error boxes.
* `Papers.«arxiv-2511.03577».IsDispersionBound`: Dataset dispersion bound $\delta$ on
  $\mathcal{X} \times \mathcal{U}$ with respect to $\|\cdot\|_\infty$.
* `Papers.«arxiv-2511.03577».inflatedErrorBox`: Sample-derived error box inflated by
  $L_{e_i} \delta$.
* `Papers.«arxiv-2511.03577».inflatedErrorBox_isOverApproxErrorSet`: Global error inclusion
  guarantee for the dispersion-inflated error box.
* `Papers.«arxiv-2511.03577».horizRow`: Horizontal row concatenation $[A \;\; B]_{i,:}$.
* `Papers.«arxiv-2511.03577».horizRow_linfty_opNorm_eq`: Induced $\ell^\infty \to \ell^\infty$
  operator norm identity $\|[A \;\; B]_{i,:}\|_{\infty \to \infty} = \sum_j |A_{ij}| + \sum_k
  |B_{ik}|$.
* `Papers.«arxiv-2511.03577».linearError_component_lipschitz`: Componentwise Lipschitz bound
  $L_{e_i} \le L_{f_i} + \|[A \;\; B]_{i,:}\|_{\infty \to \infty}$.
* `Papers.«arxiv-2511.03577».eulerError_component_lipschitz`: Forward-Euler componentwise
  Lipschitz bound
  $L_{e_i} \le \kappa L_{f_{\mathrm{cont},i}} + \|[A - I \;\; B]_{i,:}\|_{\infty \to \infty}$.

## Source correspondence

* Remark 1 (`\label{rem:existence}`), `main.tex:202` (convexity of the error set $\mathcal{E}$).
* Equations `(15)`–`(16)` and Lipschitz bound `main.tex:324-337`, Section IV
  (`\label{sec:computingOA}`).
* Equation `(24)` (`\label{eq:Euler}`) and Lipschitz bound `main.tex:432-437`, Section VI.
-/

public section

namespace Papers.arxiv_2511_03577

open Matrix
open scoped Matrix.Norms.Operator

section DispersionBox

variable {nx nu : ℕ}

/-- Axis-aligned error box
$\mathcal{E} = \prod_{i=1}^{n_x} [\underline{\epsilon}_i, \overline{\epsilon}_i]$
in $\mathbb{R}^{n_x}$. -/
def axisAlignedBox (epsLo epsHi : Fin nx → ℝ) : Set (Fin nx → ℝ) :=
  { e | ∀ i, epsLo i ≤ e i ∧ e i ≤ epsHi i }

@[simp]
theorem mem_axisAlignedBox_iff {epsLo epsHi e : Fin nx → ℝ} :
    e ∈ axisAlignedBox epsLo epsHi ↔ ∀ i, epsLo i ≤ e i ∧ e i ≤ epsHi i :=
  Iff.rfl

private theorem axisAlignedBox_eq_univ_pi (epsLo epsHi : Fin nx → ℝ) :
    axisAlignedBox epsLo epsHi = Set.univ.pi (fun i ↦ Set.Icc (epsLo i) (epsHi i)) := by
  ext e
  simp [axisAlignedBox, Pi.le_def, forall_and]

/-- **Remark 1 (`main.tex:202`)**: every axis-aligned error box
$\mathcal{E} = \prod_{i=1}^{n_x} [\underline{\epsilon}_i, \overline{\epsilon}_i]$ is convex. -/
theorem axisAlignedBox_convex (epsLo epsHi : Fin nx → ℝ) :
    Convex ℝ (axisAlignedBox epsLo epsHi) := by
  rw [axisAlignedBox_eq_univ_pi]
  exact convex_pi fun i _ ↦ convex_Icc (epsLo i) (epsHi i)

/-- Every axis-aligned error box
$\mathcal{E} = \prod_{i=1}^{n_x} [\underline{\epsilon}_i, \overline{\epsilon}_i]$ is compact. -/
theorem axisAlignedBox_isCompact (epsLo epsHi : Fin nx → ℝ) :
    IsCompact (axisAlignedBox epsLo epsHi) := by
  rw [axisAlignedBox_eq_univ_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- An axis-aligned error box
$\prod_{i=1}^{n_x} [\underline{\epsilon}_i, \overline{\epsilon}_i]$ is nonempty if and only if
$\underline{\epsilon}_i \le \overline{\epsilon}_i$ for every coordinate $i$. -/
theorem axisAlignedBox_nonempty_iff (epsLo epsHi : Fin nx → ℝ) :
    (axisAlignedBox epsLo epsHi).Nonempty ↔ ∀ i, epsLo i ≤ epsHi i := by
  rw [axisAlignedBox_eq_univ_pi, Set.univ_pi_nonempty_iff]
  simp [Set.nonempty_Icc]

/-- Dataset dispersion bound `(15)`: $\mathcal{D} \subseteq \mathcal{X} \times \mathcal{U}$ has
dispersion at most $\delta$ in $\mathcal{X} \times \mathcal{U}$ under $\|\cdot\|_\infty$ when
every $(x, u) \in \mathcal{X} \times \mathcal{U}$ lies within $\ell^\infty$-distance $\delta$ of
some sample $(x^j, u^j) \in \mathcal{D}$. -/
def IsDispersionBound (X : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ))
    (D : Set ((Fin nx → ℝ) × (Fin nu → ℝ))) (δ : ℝ) : Prop :=
  ∀ x ∈ X, ∀ u ∈ U, ∃ p ∈ D, max ‖x - p.1‖ ‖u - p.2‖ ≤ δ

@[simp]
theorem isDispersionBound_iff {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)}
    {D : Set ((Fin nx → ℝ) × (Fin nu → ℝ))} {δ : ℝ} :
    IsDispersionBound X U D δ ↔
      ∀ x ∈ X, ∀ u ∈ U, ∃ p ∈ D, max ‖x - p.1‖ ‖u - p.2‖ ≤ δ :=
  Iff.rfl

/-- Dispersion-inflated axis-aligned error box `(16)` with bounds
$\underline{\epsilon}_i = \underline{\epsilon}_i^{\mathcal{D}} - L_{e_i} \delta$ and
$\overline{\epsilon}_i = \overline{\epsilon}_i^{\mathcal{D}} + L_{e_i} \delta$. -/
def inflatedErrorBox (epsLoD epsHiD Le : Fin nx → ℝ) (δ : ℝ) : Set (Fin nx → ℝ) :=
  axisAlignedBox (fun i ↦ epsLoD i - Le i * δ) (fun i ↦ epsHiD i + Le i * δ)

@[simp]
theorem mem_inflatedErrorBox_iff {epsLoD epsHiD Le e : Fin nx → ℝ} {δ : ℝ} :
    e ∈ inflatedErrorBox epsLoD epsHiD Le δ ↔
      ∀ i, epsLoD i - Le i * δ ≤ e i ∧ e i ≤ epsHiD i + Le i * δ :=
  Iff.rfl

/-- **Remark 1 (`main.tex:202`)**: the dispersion-inflated error box `(16)` is convex. -/
theorem inflatedErrorBox_convex (epsLoD epsHiD Le : Fin nx → ℝ) (δ : ℝ) :
    Convex ℝ (inflatedErrorBox epsLoD epsHiD Le δ) :=
  axisAlignedBox_convex _ _

/-- The dispersion-inflated error box `(16)` is compact. -/
theorem inflatedErrorBox_isCompact (epsLoD epsHiD Le : Fin nx → ℝ) (δ : ℝ) :
    IsCompact (inflatedErrorBox epsLoD epsHiD Le δ) :=
  axisAlignedBox_isCompact _ _

/-- **Section IV global error inclusion (`main.tex:333-337`)**: if the approximation error
satisfies $\underline{\epsilon}_i^{\mathcal{D}} \le e_i(x^j, u^j) \le
\overline{\epsilon}_i^{\mathcal{D}}$ on a dataset $\mathcal{D}$ of dispersion $\delta$, and
each component $e_i$ has $\ell^\infty$-Lipschitz constant $L_{e_i} \ge 0$ on
$\mathcal{X} \times \mathcal{U}$, then the inflated box
$\mathcal{E} = \prod_{i=1}^{n_x} [\underline{\epsilon}_i^{\mathcal{D}} - L_{e_i}\delta,
\overline{\epsilon}_i^{\mathcal{D}} + L_{e_i}\delta]$ satisfies the global inclusion
$e(x, u) \in \mathcal{E}$ for all $(x, u) \in \mathcal{X} \times \mathcal{U}$. -/
theorem inflatedErrorBox_isOverApproxErrorSet
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)}
    {D : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    {epsLoD epsHiD Le : Fin nx → ℝ} {δ : ℝ}
    (hLe_nonneg : ∀ i, 0 ≤ Le i)
    (hdisp : IsDispersionBound X U D δ)
    (hsample : ∀ p ∈ D, ∀ i,
      epsLoD i ≤ errorFn f fhat p.1 p.2 i ∧ errorFn f fhat p.1 p.2 i ≤ epsHiD i)
    (hlip : ∀ x ∈ X, ∀ u ∈ U, ∀ p ∈ D, ∀ i,
      |errorFn f fhat x u i - errorFn f fhat p.1 p.2 i| ≤ Le i * max ‖x - p.1‖ ‖u - p.2‖) :
    IsOverApproxErrorSet f fhat X U (inflatedErrorBox epsLoD epsHiD Le δ) := by
  rw [isOverApproxErrorSet_iff]
  intro x hx u hu
  rw [mem_inflatedErrorBox_iff]
  obtain ⟨p, hpD, hpdist⟩ := isDispersionBound_iff.mp hdisp x hx u hu
  intro i
  obtain ⟨hlo, hhi⟩ := hsample p hpD i
  have hdiff := abs_le.mp ((hlip x hx u hu p hpD i).trans
    (mul_le_mul_of_nonneg_left hpdist (hLe_nonneg i)))
  simp only [errorFn_apply] at hlo hhi hdiff
  exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩

/-- Row-wise $\ell^1$ bound for matrix-vector multiplication: for any matrix $M$,
$|(M v)_i - (M v')_i| \le (\sum_j |M_{ij}|) \|v - v'\|_\infty$. -/
theorem abs_mulVec_sub_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v v' : Fin n → ℝ) (i : Fin m) :
    |(M *ᵥ v) i - (M *ᵥ v') i| ≤ (∑ j, |M i j|) * ‖v - v'‖ := by
  calc
    |(M *ᵥ v) i - (M *ᵥ v') i|
      = |∑ j, M i j * (v j - v' j)| := by
        simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
    _ ≤ ∑ j, |M i j * (v j - v' j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |M i j| * |v j - v' j| := by simp only [abs_mul]
    _ ≤ ∑ j, |M i j| * ‖v - v'‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - v') j
    _ = (∑ j, |M i j|) * ‖v - v'‖ := by rw [← Finset.sum_mul]

/-- Horizontal concatenation $[A \;\; B]_{i,:} \in \mathbb{R}^{1 \times (m + k)}$ of the $i$-th
rows of $A \in \mathbb{R}^{n_x \times m}$ and $B \in \mathbb{R}^{n_x \times k}$. -/
@[expose] def horizRow {m k : ℕ} (A : Matrix (Fin nx) (Fin m) ℝ)
    (B : Matrix (Fin nx) (Fin k) ℝ) (i : Fin nx) : Matrix (Fin 1) (Fin m ⊕ Fin k) ℝ :=
  Matrix.of fun _ j ↦ Sum.elim (A i) (B i) j

@[simp]
theorem horizRow_apply {m k : ℕ} (A : Matrix (Fin nx) (Fin m) ℝ)
    (B : Matrix (Fin nx) (Fin k) ℝ) (i : Fin nx) (r : Fin 1) (j : Fin m ⊕ Fin k) :
    horizRow A B i r j = Sum.elim (A i) (B i) j :=
  rfl

/-- Induced $\ell^\infty \to \ell^\infty$ operator norm of the concatenated row $[A \;\; B]_{i,:}$:
$\|[A \;\; B]_{i,:}\|_{\infty \to \infty} = \sum_j |A_{ij}| + \sum_k |B_{ik}|$. -/
theorem horizRow_linfty_opNorm_eq {m k : ℕ} (A : Matrix (Fin nx) (Fin m) ℝ)
    (B : Matrix (Fin nx) (Fin k) ℝ) (i : Fin nx) :
    ‖horizRow A B i‖ = (∑ j, |A i j|) + (∑ l, |B i l|) := by
  rw [Matrix.linfty_opNorm_def]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
  rw [huniv, Finset.sup_singleton, NNReal.coe_sum]
  simp [Fintype.sum_sum_type, Real.norm_eq_abs]

/-- **Section IV Lipschitz bound (`main.tex:337`)**: for a linear over-approximation
$\hat{f}(x, u) = A x + B u$, each component $e_i(x, u) = f_i(x, u) - (A x + B u)_i$ satisfies
$L_{e_i} \le L_{f_i} + \|[A \;\; B]_{i,:}\|_{\infty \to \infty}$. -/
theorem linearError_component_lipschitz
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ}
    {x x' : Fin nx → ℝ} {u u' : Fin nu → ℝ} {i : Fin nx} {Lfi : ℝ}
    (hLfi : |f x u i - f x' u' i| ≤ Lfi * max ‖x - x'‖ ‖u - u'‖) :
    |errorFn f (fun y v ↦ A *ᵥ y + B *ᵥ v) x u i -
        errorFn f (fun y v ↦ A *ᵥ y + B *ᵥ v) x' u' i| ≤
      (Lfi + (∑ j, |A i j|) + (∑ k, |B i k|)) * max ‖x - x'‖ ‖u - u'‖ := by
  have hrew :
      errorFn f (fun y v ↦ A *ᵥ y + B *ᵥ v) x u i -
        errorFn f (fun y v ↦ A *ᵥ y + B *ᵥ v) x' u' i =
      (f x u i - f x' u' i) - ((A *ᵥ x) i - (A *ᵥ x') i) - ((B *ᵥ u) i - (B *ᵥ u') i) := by
    simp only [errorFn_apply, Pi.sub_apply, Pi.add_apply]
    ring
  rw [hrew]
  have h1 : |f x u i - f x' u' i| ≤ Lfi * max ‖x - x'‖ ‖u - u'‖ := hLfi
  have h2 : |(A *ᵥ x) i - (A *ᵥ x') i| ≤ (∑ j, |A i j|) * max ‖x - x'‖ ‖u - u'‖ :=
    (abs_mulVec_sub_le A x x' i).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have h3 : |(B *ᵥ u) i - (B *ᵥ u') i| ≤ (∑ k, |B i k|) * max ‖x - x'‖ ‖u - u'‖ :=
    (abs_mulVec_sub_le B u u' i).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  calc
    |(f x u i - f x' u' i) - ((A *ᵥ x) i - (A *ᵥ x') i) - ((B *ᵥ u) i - (B *ᵥ u') i)|
      ≤ |(f x u i - f x' u' i) - ((A *ᵥ x) i - (A *ᵥ x') i)| +
          |((B *ᵥ u) i - (B *ᵥ u') i)| := abs_sub _ _
    _ ≤ |f x u i - f x' u' i| + |((A *ᵥ x) i - (A *ᵥ x') i)| +
          |((B *ᵥ u) i - (B *ᵥ u') i)| := by gcongr; exact abs_sub _ _
    _ ≤ Lfi * max ‖x - x'‖ ‖u - u'‖ +
          (∑ j, |A i j|) * max ‖x - x'‖ ‖u - u'‖ +
          (∑ k, |B i k|) * max ‖x - x'‖ ‖u - u'‖ := add_le_add (add_le_add h1 h2) h3
    _ = (Lfi + (∑ j, |A i j|) + (∑ k, |B i k|)) * max ‖x - x'‖ ‖u - u'‖ := by ring

/-- **Section IV Lipschitz bound (`main.tex:337`)** stated directly in terms of the induced
$\ell^\infty \to \ell^\infty$ operator norm $\|[A \;\; B]_{i,:}\|_{\infty \to \infty}$. -/
theorem linearError_component_lipschitz_opNorm
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ}
    {x x' : Fin nx → ℝ} {u u' : Fin nu → ℝ} {i : Fin nx} {Lfi : ℝ}
    (hLfi : |f x u i - f x' u' i| ≤ Lfi * max ‖x - x'‖ ‖u - u'‖) :
    |errorFn f (fun y v ↦ A *ᵥ y + B *ᵥ v) x u i -
        errorFn f (fun y v ↦ A *ᵥ y + B *ᵥ v) x' u' i| ≤
      (Lfi + ‖horizRow A B i‖) * max ‖x - x'‖ ‖u - u'‖ := by
  rw [horizRow_linfty_opNorm_eq, ← add_assoc]
  exact linearError_component_lipschitz hLfi

/-- **Section VI forward-Euler Lipschitz bound (`main.tex:432-437`)**: for a forward-Euler
discretization $f(x, u) = x + \kappa f_{\mathrm{cont}}(x, u)$ ($\kappa \ge 0$) approximated by
$A x + B u$, each component $e_i$ satisfies
$L_{e_i} \le \kappa L_{f_{\mathrm{cont},i}} + \|[A - I \;\; B]_{i,:}\|_{\infty \to \infty}$. -/
theorem eulerError_component_lipschitz
    {fcont : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ)
    {x x' : Fin nx → ℝ} {u u' : Fin nu → ℝ} {i : Fin nx} {Lfconti : ℝ}
    (hLfconti : |fcont x u i - fcont x' u' i| ≤ Lfconti * max ‖x - x'‖ ‖u - u'‖) :
    |errorFn (fun y v ↦ y + κ • fcont y v) (fun y v ↦ A *ᵥ y + B *ᵥ v) x u i -
        errorFn (fun y v ↦ y + κ • fcont y v) (fun y v ↦ A *ᵥ y + B *ᵥ v) x' u' i| ≤
      (κ * Lfconti + (∑ j, |(A - 1) i j|) + (∑ k, |B i k|)) * max ‖x - x'‖ ‖u - u'‖ := by
  have hrew :
      errorFn (fun y v ↦ y + κ • fcont y v) (fun y v ↦ A *ᵥ y + B *ᵥ v) x u i -
        errorFn (fun y v ↦ y + κ • fcont y v) (fun y v ↦ A *ᵥ y + B *ᵥ v) x' u' i =
      κ * (fcont x u i - fcont x' u' i) -
        (((A - 1) *ᵥ x) i - ((A - 1) *ᵥ x') i) -
        ((B *ᵥ u) i - (B *ᵥ u') i) := by
    have hone : ∀ y : Fin nx → ℝ, ((1 : Matrix (Fin nx) (Fin nx) ℝ) *ᵥ y) i = y i := by
      intro y
      simp
    simp only [errorFn_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sub_mulVec, hone]
    ring
  rw [hrew]
  have h1 : |κ * (fcont x u i - fcont x' u' i)| ≤ κ * Lfconti * max ‖x - x'‖ ‖u - u'‖ := by
    rw [abs_mul, abs_of_nonneg hκ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hLfconti hκ
  have h2 : |((A - 1) *ᵥ x) i - ((A - 1) *ᵥ x') i| ≤
      (∑ j, |(A - 1) i j|) * max ‖x - x'‖ ‖u - u'‖ :=
    (abs_mulVec_sub_le (A - 1) x x' i).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have h3 : |(B *ᵥ u) i - (B *ᵥ u') i| ≤ (∑ k, |B i k|) * max ‖x - x'‖ ‖u - u'‖ :=
    (abs_mulVec_sub_le B u u' i).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  calc
    |κ * (fcont x u i - fcont x' u' i) -
        (((A - 1) *ᵥ x) i - ((A - 1) *ᵥ x') i) -
        ((B *ᵥ u) i - (B *ᵥ u') i)|
      ≤ |κ * (fcont x u i - fcont x' u' i) -
          (((A - 1) *ᵥ x) i - ((A - 1) *ᵥ x') i)| +
          |((B *ᵥ u) i - (B *ᵥ u') i)| := abs_sub _ _
    _ ≤ |κ * (fcont x u i - fcont x' u' i)| +
          |((A - 1) *ᵥ x) i - ((A - 1) *ᵥ x') i| +
          |((B *ᵥ u) i - (B *ᵥ u') i)| := by gcongr; exact abs_sub _ _
    _ ≤ κ * Lfconti * max ‖x - x'‖ ‖u - u'‖ +
          (∑ j, |(A - 1) i j|) * max ‖x - x'‖ ‖u - u'‖ +
          (∑ k, |B i k|) * max ‖x - x'‖ ‖u - u'‖ := add_le_add (add_le_add h1 h2) h3
    _ = (κ * Lfconti + (∑ j, |(A - 1) i j|) + (∑ k, |B i k|)) * max ‖x - x'‖ ‖u - u'‖ := by ring

/-- **Section VI forward-Euler Lipschitz bound (`main.tex:436`)** stated directly in terms of
the induced $\ell^\infty \to \ell^\infty$ operator norm $\|[A -
  I \;\; B]_{i,:}\|_{\infty \to \infty}$. -/
theorem eulerError_component_lipschitz_opNorm
    {fcont : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ)
    {x x' : Fin nx → ℝ} {u u' : Fin nu → ℝ} {i : Fin nx} {Lfconti : ℝ}
    (hLfconti : |fcont x u i - fcont x' u' i| ≤ Lfconti * max ‖x - x'‖ ‖u - u'‖) :
    |errorFn (fun y v ↦ y + κ • fcont y v) (fun y v ↦ A *ᵥ y + B *ᵥ v) x u i -
        errorFn (fun y v ↦ y + κ • fcont y v) (fun y v ↦ A *ᵥ y + B *ᵥ v) x' u' i| ≤
      (κ * Lfconti + ‖horizRow (A - 1) B i‖) * max ‖x - x'‖ ‖u - u'‖ := by
  rw [horizRow_linfty_opNorm_eq, ← add_assoc]
  exact eulerError_component_lipschitz hκ hLfconti

end DispersionBox

end Papers.arxiv_2511_03577
