module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsalan Hojjat Ansari, Olaoluwa Jeremiah
   Omidire, "Convergence of C-Class Enriched Hardy-Rogers Contractions in some Banach Spaces",
   arXiv:2506.17806v1, https://arxiv.org/abs/2506.17806v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.CClassFunction
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Control Functions, Monotone Triples, Cauchy Extraction, and Averaged Maps

Foundational control classes, non-Cauchy subsequence extraction, Banach operator pairs, and
averaged mappings on normed linear spaces, formalizing Section 1 and Section 2 preliminaries of
Ansari and Omidire, *Convergence of $C$-class Enriched Hardy–Rogers Contractions in Some Banach
Spaces* (`arXiv:2506.17806`).

## Main declarations

- `Papers.arxiv_2506_17806.IsAlteringDistance`, `Papers.arxiv_2506_17806.examplePsi`,
  `Papers.arxiv_2506_17806.isAlteringDistance_examplePsi`: Khan's altering distance functions
  ($\Psi$), complete API, canonical models, and the piecewise square-root/quadratic gauge $\psi$.
- `Papers.arxiv_2506_17806.IsAnsariControlPhi`: Ansari's positive control class $\Phi_u$ on
  $[0, \infty)$ with canonical models.
- `Papers.arxiv_2506_17806.le_of_apply_le_of_isAlteringDistance`,
  `Papers.arxiv_2506_17806.eq_zero_of_tendsto_le_of_isAlteringDistance`: order-reflection and
  sequential limit-elimination lemmas combining $C$-class functions (`IsCClassFunction`) with
  altering distance gauges and $\Phi_u$ controls.
- `Papers.arxiv_2506_17806.IsMonotoneTriple`,
  `Papers.arxiv_2506_17806.isMonotoneTriple_exampleSqrtPiecewise`,
  `Papers.arxiv_2506_17806.not_isMonotoneTriple_exampleSqPiecewise`: monotone triples
  $(\psi, \varphi, G)$ together with the paper's positive and negative examples.
- `Papers.arxiv_2506_17806.exists_subseq_dist_tendsto_five_of_not_cauchySeq`,
  `Papers.arxiv_2506_17806.exists_subseq_norm_sub_tendsto_five_of_not_cauchySeq`: five-limit
  subsequence extraction for non-Cauchy sequences with vanishing consecutive steps on arbitrary
  pseudometric and seminormed spaces.
- `Papers.arxiv_2506_17806.IsBanachOperatorPairOn`, `Papers.arxiv_2506_17806.averagedMap`,
  `Papers.arxiv_2506_17806.fixedPoints_averagedMap_eq`: Banach operator pairs on nonempty subsets
  of normed spaces and Krasnoselskii averaged mappings with exact fixed-point preservation for
  $c \in (0, 1]$.

## Source correspondence

- `MANUSCRIPT_ANSARI_OMIDIRE__1_.tex`:
  - Section 1, Definition 1.1 (lines 91–94): commuting maps via `Function.Commute` and
    `Function.Commute.comp_eq`.
  - Section 2, Definition 2.1 (lines 98–109): `IsCClassFunction` and `IsPointedCClassFunction`
    (`PaperLib.Topology.FixedPoint.CClassFunction`).
  - Section 2, Definition 2.2 (lines 112–121): `Papers.arxiv_2506_17806.IsAlteringDistance`.
  - Section 2, Definition 2.3 (lines 123–131): `Papers.arxiv_2506_17806.IsAnsariControlPhi`.
  - Section 2, Definition 2.4 and Examples 2.5–2.6 (lines 133–167):
    `Papers.arxiv_2506_17806.IsMonotoneTriple`,
    `Papers.arxiv_2506_17806.isMonotoneTriple_exampleSqrtPiecewise`,
    `Papers.arxiv_2506_17806.not_isMonotoneTriple_exampleSqPiecewise`.
  - Section 2, Lemma 2.7 (lines 169–191):
    `Papers.arxiv_2506_17806.exists_subseq_dist_tendsto_five_of_not_cauchySeq` and
    `Papers.arxiv_2506_17806.exists_subseq_norm_sub_tendsto_five_of_not_cauchySeq`.
  - Section 2, Definition 2.8 (lines 193–205): `Papers.arxiv_2506_17806.IsBanachOperatorPairOn`.
  - Section 2, Lemma 2.14 (lines 251–257): `Papers.arxiv_2506_17806.averagedMap`,
    `Papers.arxiv_2506_17806.averagedMap_mapsTo`,
    `Papers.arxiv_2506_17806.fixedPoints_averagedMap_eq`.
-/

public section

namespace Papers.arxiv_2506_17806

open Metric Set Filter Function
open scoped Topology

section AlteringDistance

/-- Khan's class $\Psi$ of altering distance functions on $[0, \infty)$: a real map $\psi$
belongs to $\Psi$ if $\psi([0, \infty)) \subseteq [0, \infty)$, $\psi$ is nondecreasing and
continuous on $[0, \infty)$, and $\psi(t) = 0 \iff t = 0$ for all $t \ge 0$. -/
@[nolint defsWithUnderscore]
def IsAlteringDistance (ψ : ℝ → ℝ) : Prop :=
  MapsTo ψ (Ici 0) (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧
    ∀ t ≥ 0, ψ t = 0 ↔ t = 0

/-- Unfolding identity for `IsAlteringDistance ψ`. -/
lemma isAlteringDistance_def (ψ : ℝ → ℝ) :
    IsAlteringDistance ψ = (MapsTo ψ (Ici 0) (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
      ContinuousOn ψ (Ici 0) ∧ ∀ t ≥ 0, ψ t = 0 ↔ t = 0) := by
  rfl

/-- Unfolding characterization of `IsAlteringDistance ψ`. -/
@[grind =]
lemma isAlteringDistance_iff {ψ : ℝ → ℝ} :
    IsAlteringDistance ψ ↔
      MapsTo ψ (Ici 0) (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧
        ∀ t ≥ 0, ψ t = 0 ↔ t = 0 :=
  Iff.rfl

/-- Every altering distance function maps $[0, \infty)$ into $[0, \infty)$. -/
theorem IsAlteringDistance.mapsTo {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) :
    MapsTo ψ (Ici 0) (Ici 0) :=
  hψ.1

/-- Every altering distance function is nonnegative on $[0, \infty)$. -/
theorem IsAlteringDistance.nonneg {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ ψ t :=
  hψ.1 ht

/-- Every altering distance function is nondecreasing on $[0, \infty)$. -/
theorem IsAlteringDistance.monotoneOn {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) :
    MonotoneOn ψ (Ici 0) :=
  hψ.2.1

/-- Every altering distance function is continuous on $[0, \infty)$. -/
theorem IsAlteringDistance.continuousOn {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) :
    ContinuousOn ψ (Ici 0) :=
  hψ.2.2.1

/-- On $[0, \infty)$, an altering distance function vanishes if and only if its argument is $0$. -/
theorem IsAlteringDistance.eq_zero_iff {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) {t : ℝ}
    (ht : 0 ≤ t) : ψ t = 0 ↔ t = 0 :=
  hψ.2.2.2 t ht

/-- Every altering distance function vanishes at $0$. -/
theorem IsAlteringDistance.map_zero {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) : ψ 0 = 0 :=
  (hψ.eq_zero_iff le_rfl).mpr rfl

/-- Every altering distance function is strictly positive on $(0, \infty)$. -/
theorem IsAlteringDistance.pos_of_pos {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) {t : ℝ}
    (ht : 0 < t) : 0 < ψ t :=
  lt_of_le_of_ne (hψ.nonneg ht.le) fun h ↦ ht.ne' ((hψ.eq_zero_iff ht.le).mp h.symm)

/-- Congruence of `IsAlteringDistance` under pointwise agreement on $[0, \infty)$. -/
theorem IsAlteringDistance.congr {ψ₁ ψ₂ : ℝ → ℝ} (hψ : IsAlteringDistance ψ₁)
    (heq : EqOn ψ₁ ψ₂ (Ici 0)) : IsAlteringDistance ψ₂ := by
  refine ⟨hψ.mapsTo.congr heq, hψ.monotoneOn.congr heq, hψ.continuousOn.congr heq.symm, ?_⟩
  intro t ht
  rw [← heq ht]
  exact hψ.eq_zero_iff ht

/-- Pointwise agreement on $[0, \infty)$ preserves `IsAlteringDistance`. -/
theorem isAlteringDistance_congr {ψ₁ ψ₂ : ℝ → ℝ} (heq : EqOn ψ₁ ψ₂ (Ici 0)) :
    IsAlteringDistance ψ₁ ↔ IsAlteringDistance ψ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- The identity function on $\mathbb{R}$ is an altering distance function. -/
theorem isAlteringDistance_id : IsAlteringDistance id :=
  ⟨fun _ ht ↦ ht, monotoneOn_id, continuousOn_id, fun _ _ ↦ Iff.rfl⟩

/-- The square-root function `Real.sqrt` is an altering distance function. -/
theorem isAlteringDistance_sqrt : IsAlteringDistance Real.sqrt :=
  ⟨fun _ _ ↦ Real.sqrt_nonneg _, fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy,
    Real.continuous_sqrt.continuousOn, fun _ ht ↦ Real.sqrt_eq_zero ht⟩

/-- The piecewise altering distance function defined by $\psi(x) = \sqrt{x}$ for $x \le 1$ and
$\psi(x) = x^2$ for $x > 1$. -/
@[nolint defsWithUnderscore]
noncomputable def examplePsi (x : ℝ) : ℝ :=
  if x ≤ 1 then Real.sqrt x else x ^ 2

/-- Unfolding identity for `examplePsi`. -/
lemma examplePsi_def : examplePsi = fun x : ℝ ↦ if x ≤ 1 then Real.sqrt x else x ^ 2 := by
  rfl

/-- Evaluation formula for `examplePsi x`. -/
@[simp, grind =]
lemma examplePsi_apply (x : ℝ) :
    examplePsi x = if x ≤ 1 then Real.sqrt x else x ^ 2 := by
  rfl

/-- For $x \le 1$, `examplePsi x` evaluates to $\sqrt{x}$. -/
lemma examplePsi_of_le_one {x : ℝ} (hx : x ≤ 1) : examplePsi x = Real.sqrt x := by
  simp [hx]

/-- For $x > 1$, `examplePsi x` evaluates to $x^2$. -/
lemma examplePsi_of_one_lt {x : ℝ} (hx : 1 < x) : examplePsi x = x ^ 2 := by
  simp [not_le.mpr hx]

/-- The piecewise function `examplePsi` belongs to $\Psi$. -/
theorem isAlteringDistance_examplePsi : IsAlteringDistance examplePsi := by
  have hmaps : MapsTo examplePsi (Ici 0) (Ici 0) := fun x _ ↦ by
    by_cases hx : x ≤ 1
    · rw [examplePsi_of_le_one hx]
      exact Real.sqrt_nonneg x
    · rw [examplePsi_of_one_lt (not_le.mp hx)]
      exact sq_nonneg x
  have hmono : MonotoneOn examplePsi (Ici 0) := fun x hx y hy hxy ↦ by
    by_cases hy1 : y ≤ 1
    · rw [examplePsi_of_le_one (hxy.trans hy1), examplePsi_of_le_one hy1]
      exact Real.sqrt_le_sqrt hxy
    · have hy_gt : 1 < y := not_le.mp hy1
      rw [examplePsi_of_one_lt hy_gt]
      by_cases hx1 : x ≤ 1
      · rw [examplePsi_of_le_one hx1]
        have hsqrt1 : Real.sqrt x ≤ 1 := by
          simpa using Real.sqrt_le_sqrt hx1
        have h1_lt : 1 < y ^ 2 := by nlinarith
        exact hsqrt1.trans h1_lt.le
      · rw [examplePsi_of_one_lt (not_le.mp hx1)]
        exact sq_le_sq' (by linarith [mem_Ici.mp hx, mem_Ici.mp hy]) hxy
  have hcont : ContinuousOn examplePsi (Ici 0) := by
    have h1 : ContinuousOn examplePsi (Icc 0 1) :=
      Real.continuous_sqrt.continuousOn.congr fun x hx ↦ examplePsi_of_le_one hx.2
    have h2 : ContinuousOn examplePsi (Ici 1) := by
      refine (continuous_pow 2).continuousOn.congr fun x hx ↦ ?_
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx1
      · simp
      · exact examplePsi_of_one_lt hx1
    have hunion : Ici (0 : ℝ) = Icc 0 1 ∪ Ici 1 := by
      ext x
      simp only [mem_Ici, mem_union, mem_Icc]
      constructor
      · intro hx0
        rcases le_or_gt x 1 with hx1 | hx1
        · exact Or.inl ⟨hx0, hx1⟩
        · exact Or.inr hx1.le
      · rintro (⟨hx0, _⟩ | hx1)
        · exact hx0
        · linarith
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  refine ⟨hmaps, hmono, hcont, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · rw [examplePsi_of_le_one ht1]
    exact Real.sqrt_eq_zero ht
  · have ht_gt : 1 < t := not_le.mp ht1
    rw [examplePsi_of_one_lt ht_gt, sq_eq_zero_iff]

end AlteringDistance

section AnsariControlPhi

/-- Ansari's auxiliary control class $\Phi_u$ on $[0, \infty)$: a real function $\varphi$
belongs to $\Phi_u$ if it maps $[0, \infty)$ into $[0, \infty)$, is continuous on $[0, \infty)$,
and satisfies $\varphi(t) > 0$ for every $t > 0$ (with $\varphi(0) \ge 0$). -/
@[nolint defsWithUnderscore]
def IsAnsariControlPhi (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ t > 0, 0 < φ t

/-- Unfolding identity for `IsAnsariControlPhi φ`. -/
lemma isAnsariControlPhi_def (φ : ℝ → ℝ) :
    IsAnsariControlPhi φ =
      (MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ t > 0, 0 < φ t) := by
  rfl

/-- Unfolding characterization of `IsAnsariControlPhi φ`. -/
@[grind =]
lemma isAnsariControlPhi_iff {φ : ℝ → ℝ} :
    IsAnsariControlPhi φ ↔
      MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ t > 0, 0 < φ t :=
  Iff.rfl

/-- Every function in $\Phi_u$ maps $[0, \infty)$ into $[0, \infty)$. -/
theorem IsAnsariControlPhi.mapsTo {φ : ℝ → ℝ} (hφ : IsAnsariControlPhi φ) :
    MapsTo φ (Ici 0) (Ici 0) :=
  hφ.1

/-- Every function in $\Phi_u$ is nonnegative on $[0, \infty)$. -/
theorem IsAnsariControlPhi.nonneg {φ : ℝ → ℝ} (hφ : IsAnsariControlPhi φ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ φ t :=
  hφ.1 ht

/-- Every function in $\Phi_u$ is continuous on $[0, \infty)$. -/
theorem IsAnsariControlPhi.continuousOn {φ : ℝ → ℝ} (hφ : IsAnsariControlPhi φ) :
    ContinuousOn φ (Ici 0) :=
  hφ.2.1

/-- Every function in $\Phi_u$ is strictly positive on $(0, \infty)$. -/
theorem IsAnsariControlPhi.pos_of_pos {φ : ℝ → ℝ} (hφ : IsAnsariControlPhi φ) {t : ℝ}
    (ht : 0 < t) : 0 < φ t :=
  hφ.2.2 t ht

/-- Congruence of `IsAnsariControlPhi` under pointwise agreement on $[0, \infty)$. -/
theorem IsAnsariControlPhi.congr {φ₁ φ₂ : ℝ → ℝ} (hφ : IsAnsariControlPhi φ₁)
    (heq : EqOn φ₁ φ₂ (Ici 0)) : IsAnsariControlPhi φ₂ := by
  refine ⟨hφ.mapsTo.congr heq, hφ.continuousOn.congr heq.symm, fun t ht ↦ ?_⟩
  rw [← heq ht.le]
  exact hφ.pos_of_pos ht

/-- Pointwise agreement on $[0, \infty)$ preserves `IsAnsariControlPhi`. -/
theorem isAnsariControlPhi_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsAnsariControlPhi φ₁ ↔ IsAnsariControlPhi φ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every altering distance function belongs to $\Phi_u$. -/
theorem IsAlteringDistance.isAnsariControlPhi {ψ : ℝ → ℝ} (hψ : IsAlteringDistance ψ) :
    IsAnsariControlPhi ψ :=
  ⟨hψ.mapsTo, hψ.continuousOn, fun _ ht ↦ hψ.pos_of_pos ht⟩

/-- The identity function belongs to $\Phi_u$. -/
theorem isAnsariControlPhi_id : IsAnsariControlPhi id :=
  isAlteringDistance_id.isAnsariControlPhi

/-- The square-root function belongs to $\Phi_u$. -/
theorem isAnsariControlPhi_sqrt : IsAnsariControlPhi Real.sqrt :=
  isAlteringDistance_sqrt.isAnsariControlPhi

/-- The squaring function $t \mapsto t^2$ belongs to $\Phi_u$. -/
theorem isAnsariControlPhi_sq : IsAnsariControlPhi (fun t : ℝ ↦ t ^ 2) :=
  ⟨fun _ _ ↦ sq_nonneg _, (continuous_pow 2).continuousOn, fun _ ht ↦ sq_pos_of_pos ht⟩

/-- Positive linear scalings $t \mapsto c t$ ($c > 0$) belong to $\Phi_u$. -/
theorem isAnsariControlPhi_const_mul {c : ℝ} (hc : 0 < c) :
    IsAnsariControlPhi (fun t : ℝ ↦ c * t) :=
  ⟨fun _ ht ↦ mul_nonneg hc.le ht, (continuous_const.mul continuous_id).continuousOn,
    fun _ ht ↦ mul_pos hc ht⟩

end AnsariControlPhi

section CClassAlteringAbsorption

/-- Order-reflection for $C$-class altering-distance inequalities: if $G \in \mathcal{C}$,
$\psi \in \Psi$, $\varphi \in \Phi_u$, $a, b \ge 0$, and $\psi(a) \le G(\psi(b), \varphi(b))$,
then $a \le b$ (even when $\psi$ is only nondecreasing rather than strictly increasing). -/
theorem le_of_apply_le_of_isAlteringDistance {G : ℝ → ℝ → ℝ} {ψ φ : ℝ → ℝ} {a b : ℝ}
    (hG : IsCClassFunction G) (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : ψ a ≤ G (ψ b) (φ b)) : a ≤ b := by
  by_contra hlt
  have hba : b < a := not_le.mp hlt
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have h0 : ψ a ≤ 0 :=
      hle.trans (by simpa [hψ.map_zero] using hG.map_zero_left_le (hφ.nonneg hb))
    have ha0 : a = 0 := (hψ.eq_zero_iff ha).mp (le_antisymm h0 (hψ.nonneg ha))
    linarith
  · have hlt_psi : G (ψ b) (φ b) < ψ b :=
      hG.lt_left (hψ.pos_of_pos hb_pos) (hφ.pos_of_pos hb_pos)
    have hmono : ψ b ≤ ψ a := hψ.monotoneOn hb ha hba.le
    linarith

/-- Strict descent at positive right arguments: if $G \in \mathcal{C}$, $\psi \in \Psi$,
$\varphi \in \Phi_u$, $a \ge 0$, $b > 0$, and $\psi(a) \le G(\psi(b), \varphi(b))$, then
$a < b$. -/
theorem lt_of_pos_of_apply_le_of_isAlteringDistance {G : ℝ → ℝ → ℝ} {ψ φ : ℝ → ℝ} {a b : ℝ}
    (hG : IsCClassFunction G) (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ)
    (ha : 0 ≤ a) (hb : 0 < b) (hle : ψ a ≤ G (ψ b) (φ b)) : a < b := by
  have hlt_psi : G (ψ b) (φ b) < ψ b := hG.lt_left (hψ.pos_of_pos hb) (hφ.pos_of_pos hb)
  by_contra hnot
  have hmono : ψ b ≤ ψ a := hψ.monotoneOn hb.le ha (not_lt.mp hnot)
  linarith

/-- Zero-reflection at $b = 0$: if $G \in \mathcal{C}$, $\psi \in \Psi$, $\varphi \in \Phi_u$,
$a \ge 0$, and $\psi(a) \le G(\psi(0), \varphi(0))$, then $a = 0$. -/
theorem eq_zero_of_apply_le_zero_of_isAlteringDistance {G : ℝ → ℝ → ℝ} {ψ φ : ℝ → ℝ} {a : ℝ}
    (hG : IsCClassFunction G) (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ)
    (ha : 0 ≤ a) (hle : ψ a ≤ G (ψ 0) (φ 0)) : a = 0 :=
  le_antisymm (le_of_apply_le_of_isAlteringDistance hG hψ hφ ha le_rfl hle) ha

/-- Sequential limit elimination for $C$-class altering-distance inequalities: if
$G \in \mathcal{C}$, $\psi \in \Psi$, $\varphi \in \Phi_u$, $a_n \to L$, $b_n \to M$ with
$a_n, b_n \ge 0$, $M \le L$, and $\psi(a_n) \le G(\psi(b_n), \varphi(b_n))$ eventually, then
$L = 0$ and $M = 0$. -/
theorem eq_zero_of_tendsto_le_of_isAlteringDistance {G : ℝ → ℝ → ℝ} {ψ φ : ℝ → ℝ}
    {a b : ℕ → ℝ} {L M : ℝ}
    (hG : IsCClassFunction G) (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ)
    (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) (hML : M ≤ L)
    (hle : ∀ᶠ n in atTop, ψ (a n) ≤ G (ψ (b n)) (φ (b n))) : L = 0 ∧ M = 0 := by
  have hL0 : 0 ≤ L := ge_of_tendsto' ha ha0
  have hM0 : 0 ≤ M := ge_of_tendsto' hb hb0
  have ha_within : Tendsto a atTop (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha (Eventually.of_forall ha0)
  have hb_within : Tendsto b atTop (𝓝[Ici 0] M) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb (Eventually.of_forall hb0)
  have hψa : Tendsto (fun n ↦ ψ (a n)) atTop (𝓝 (ψ L)) :=
    (hψ.continuousOn L hL0).tendsto.comp ha_within
  have hψb : Tendsto (fun n ↦ ψ (b n)) atTop (𝓝 (ψ M)) :=
    (hψ.continuousOn M hM0).tendsto.comp hb_within
  have hφb : Tendsto (fun n ↦ φ (b n)) atTop (𝓝 (φ M)) :=
    (hφ.continuousOn M hM0).tendsto.comp hb_within
  have hpair : Tendsto (fun n ↦ (ψ (b n), φ (b n))) atTop
      (𝓝[Ici 0 ×ˢ Ici 0] (ψ M, φ M)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hψb.prodMk_nhds hφb)
      (Eventually.of_forall fun n ↦ ⟨hψ.nonneg (hb0 n), hφ.nonneg (hb0 n)⟩)
  have hGb : Tendsto (fun n ↦ G (ψ (b n)) (φ (b n))) atTop (𝓝 (G (ψ M) (φ M))) :=
    (hG.continuousOn (ψ M, φ M) ⟨hψ.nonneg hM0, hφ.nonneg hM0⟩).tendsto.comp hpair
  have hlim : ψ L ≤ G (ψ M) (φ M) := le_of_tendsto_of_tendsto hψa hGb hle
  have hLM : L ≤ M := le_of_apply_le_of_isAlteringDistance hG hψ hφ hL0 hM0 hlim
  have hEq : L = M := le_antisymm hLM hML
  subst hEq
  have hL_not_pos : ¬ 0 < L := fun hpos ↦ by
    have hlt := hG.lt_left (hψ.pos_of_pos hpos) (hφ.pos_of_pos hpos)
    linarith
  have hL_zero : L = 0 := le_antisymm (not_lt.mp hL_not_pos) hL0
  exact ⟨hL_zero, hL_zero⟩

end CClassAlteringAbsorption

section MonotoneTriples

/-- A triple $(\psi, \varphi, G) \in \Psi \times \Phi_u \times \mathcal{C}$ is *monotone* if
$x \mapsto G(\psi(x), \varphi(x))$ is nondecreasing on $[0, \infty)$. -/
@[nolint defsWithUnderscore]
def IsMonotoneTriple (ψ φ : ℝ → ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  IsAlteringDistance ψ ∧ IsAnsariControlPhi φ ∧ IsCClassFunction G ∧
    MonotoneOn (fun x ↦ G (ψ x) (φ x)) (Ici 0)

/-- Unfolding identity for `IsMonotoneTriple ψ φ G`. -/
lemma isMonotoneTriple_def (ψ φ : ℝ → ℝ) (G : ℝ → ℝ → ℝ) :
    IsMonotoneTriple ψ φ G = (IsAlteringDistance ψ ∧ IsAnsariControlPhi φ ∧ IsCClassFunction G ∧
      MonotoneOn (fun x ↦ G (ψ x) (φ x)) (Ici 0)) := by
  rfl

/-- Unfolding characterization of `IsMonotoneTriple ψ φ G`. -/
@[grind =]
lemma isMonotoneTriple_iff {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} :
    IsMonotoneTriple ψ φ G ↔
      IsAlteringDistance ψ ∧ IsAnsariControlPhi φ ∧ IsCClassFunction G ∧
        MonotoneOn (fun x ↦ G (ψ x) (φ x)) (Ici 0) :=
  Iff.rfl

/-- The altering distance component of a monotone triple belongs to $\Psi$. -/
theorem IsMonotoneTriple.isAlteringDistance {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (h : IsMonotoneTriple ψ φ G) : IsAlteringDistance ψ :=
  h.1

/-- The control component of a monotone triple belongs to $\Phi_u$. -/
theorem IsMonotoneTriple.isAnsariControlPhi {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (h : IsMonotoneTriple ψ φ G) : IsAnsariControlPhi φ :=
  h.2.1

/-- The $C$-class component of a monotone triple belongs to $\mathcal{C}$. -/
theorem IsMonotoneTriple.isCClassFunction {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (h : IsMonotoneTriple ψ φ G) : IsCClassFunction G :=
  h.2.2.1

/-- The composite map $x \mapsto G(\psi(x), \varphi(x))$ of a monotone triple is nondecreasing on
$[0, \infty)$. -/
theorem IsMonotoneTriple.monotoneOn {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (h : IsMonotoneTriple ψ φ G) : MonotoneOn (fun x ↦ G (ψ x) (φ x)) (Ici 0) :=
  h.2.2.2

/-- Example of a monotone triple: $G(s, t) = s - t$, $\varphi(x) = \sqrt{x}$, and
$\psi = \mathrm{examplePsi}$. -/
theorem isMonotoneTriple_exampleSqrtPiecewise :
    IsMonotoneTriple examplePsi Real.sqrt (fun s t ↦ s - t) := by
  refine ⟨isAlteringDistance_examplePsi, isAnsariControlPhi_sqrt, isCClassFunction_sub, ?_⟩
  intro x hx y hy hxy
  dsimp only
  by_cases hy1 : y ≤ 1
  · have hx1 : x ≤ 1 := hxy.trans hy1
    rw [examplePsi_of_le_one hx1, examplePsi_of_le_one hy1, sub_self, sub_self]
  · have hy_gt : 1 < y := not_le.mp hy1
    rw [examplePsi_of_one_lt hy_gt]
    by_cases hx1 : x ≤ 1
    · rw [examplePsi_of_le_one hx1, sub_self]
      have hsy : Real.sqrt y ≤ y := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ y), Real.sqrt_nonneg y]
      nlinarith
    · have hx_gt : 1 < x := not_le.mp hx1
      rw [examplePsi_of_one_lt hx_gt]
      set u : ℝ := Real.sqrt x
      set v : ℝ := Real.sqrt y
      have hu1 : 1 ≤ u := by
        simpa [u] using Real.sqrt_le_sqrt hx_gt.le
      have huv : u ≤ v := Real.sqrt_le_sqrt hxy
      have hux : x = u ^ 2 := (Real.sq_sqrt (mem_Ici.mp hx)).symm
      have hvy : y = v ^ 2 := (Real.sq_sqrt (mem_Ici.mp hy)).symm
      rw [hux, hvy]
      have hdiff : (v ^ 2) ^ 2 - v - ((u ^ 2) ^ 2 - u) =
          (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3 - 1) := by ring
      have hfac1 : 0 ≤ v - u := sub_nonneg.mpr huv
      have hfac2 : 0 ≤ v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3 - 1 := by
        have hv1 : 1 ≤ v := hu1.trans huv
        nlinarith [pow_nonneg (zero_le_one.trans hu1) 2, pow_nonneg (zero_le_one.trans hv1) 2]
      linarith [mul_nonneg hfac1 hfac2]

/-- Example of a non-monotone triple: $G(s, t) = s - t$, $\varphi(x) = x^2$, and
$\psi = \mathrm{examplePsi}$ fails monotonicity at $1/4 < 1$. -/
theorem not_isMonotoneTriple_exampleSqPiecewise :
    ¬ IsMonotoneTriple examplePsi (fun x ↦ x ^ 2) (fun s t ↦ s - t) := by
  intro h
  have hle := h.monotoneOn (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 / 4 : ℝ) ≤ 1)
  dsimp only at hle
  have h14 : examplePsi (1 / 4 : ℝ) = 1 / 2 := by
    rw [examplePsi_of_le_one (by norm_num),
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : examplePsi (1 : ℝ) = 1 := by
    rw [examplePsi_of_le_one le_rfl]
    norm_num
  rw [h14, h1] at hle
  norm_num at hle

end MonotoneTriples

section CauchyExtraction

/-- Five-limit subsequence extraction for non-Cauchy sequences with vanishing consecutive steps on
any pseudometric space: if $d(x_n, x_{n+1}) \to 0$ and $(x_n)$ is not Cauchy, there exist
$\varepsilon > 0$ and index sequences $(m_k), (n_k)$ with $k < n_k < m_k$ such that
$d(x_{m_k}, x_{n_k}) \ge \varepsilon$, $d(x_{m_k - 1}, x_{n_k}) < \varepsilon$, and all five
distances $d(x_{m_k - 1}, x_{n_k + 1})$, $d(x_{m_k}, x_{n_k})$, $d(x_{m_k - 1}, x_{n_k})$,
$d(x_{m_k + 1}, x_{n_k + 1})$, $d(x_{m_k}, x_{n_k - 1})$ (as well as $d(x_{m_k - 1}, x_{n_k - 1})$)
converge to $\varepsilon$. -/
theorem exists_subseq_dist_tendsto_five_of_not_cauchySeq {E : Type*} [PseudoMetricSpace E]
    {x : ℕ → E} (hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (𝓝 0))
    (hcauchy : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, (∀ k, k < n k ∧ n k < m k) ∧
      (∀ k, ε ≤ dist (x (m k)) (x (n k))) ∧
      (∀ k, dist (x (m k - 1)) (x (n k)) < ε) ∧
      Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k + 1))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k - 1))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k - 1))) atTop (𝓝 ε) := by
  classical
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε, hε, hbad⟩ := hcauchy
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep (ε / 2) (half_pos hε)
  have hstep_lt : ∀ j ≥ N₀, dist (x j) (x (j + 1)) < ε / 2 := fun j hj ↦ by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₀ j hj
  have hex : ∀ k : ℕ, ∃ m n : ℕ, (k < n ∧ n < m) ∧
      ε ≤ dist (x m) (x n) ∧ dist (x (m - 1)) (x n) < ε := fun k ↦ by
    obtain ⟨a, ha, b, hb, hab_dist⟩ := hbad (k + 1 + N₀)
    have hab_ne : a ≠ b := by
      rintro rfl
      rw [dist_self] at hab_dist
      linarith
    have hmin_lt : min a b < max a b := min_lt_max.mpr hab_ne
    have hdist_mm : ε ≤ dist (x (max a b)) (x (min a b)) := by
      rcases le_total a b with hle | hle
      · simpa [min_eq_left hle, max_eq_right hle, dist_comm] using hab_dist
      · simpa [min_eq_right hle, max_eq_left hle] using hab_dist
    let n₀ : ℕ := min a b
    have hn₀_gt : k < n₀ := by
      have : k + 1 + N₀ ≤ n₀ := le_min ha hb
      omega
    have hn₀_ge : N₀ ≤ n₀ := by
      have : k + 1 + N₀ ≤ n₀ := le_min ha hb
      omega
    let P : ℕ → Prop := fun d ↦ ε ≤ dist (x (n₀ + d + 1)) (x n₀)
    have hP_ex : ∃ d, P d := ⟨max a b - n₀ - 1, by
      have hidx : n₀ + (max a b - n₀ - 1) + 1 = max a b := by omega
      simpa [P, hidx] using hdist_mm⟩
    rcases hd_eq : Nat.find hP_ex with _ | e
    · exfalso
      have hd : P 0 := hd_eq ▸ Nat.find_spec hP_ex
      have h1 : dist (x (n₀ + 1)) (x n₀) < ε / 2 := by
        simpa [dist_comm] using hstep_lt n₀ hn₀_ge
      dsimp only [P] at hd
      linarith
    · refine ⟨n₀ + e + 2, n₀, ⟨hn₀_gt, by omega⟩, ?_, ?_⟩
      · have hd : P (e + 1) := hd_eq ▸ Nat.find_spec hP_ex
        simpa [P, add_assoc] using hd
      · have hlt_find := Nat.find_min hP_ex (m := e) (hd_eq ▸ Nat.lt_succ_self e)
        simpa [P, show n₀ + e + 2 - 1 = n₀ + e + 1 by omega] using not_le.mp hlt_find
  choose m n hord hge hlt using hex
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_trans (hord k).1.le (hord k).2.le) tendsto_id
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hord k).1.le) tendsto_id
  have hm1_top : Tendsto (fun k ↦ m k - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
    change k ≤ m k - 1
    have := (hord k).1
    have := (hord k).2
    omega
  have hn1_top : Tendsto (fun k ↦ n k - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
    change k ≤ n k - 1
    have := (hord k).1
    omega
  have hstep_m1 : Tendsto (fun k ↦ dist (x (m k - 1)) (x (m k))) atTop (𝓝 0) := by
    refine (hstep.comp hm1_top).congr' (Eventually.of_forall fun k ↦ ?_)
    have hm_pos : 1 ≤ m k := by have := (hord k).1; have := (hord k).2; omega
    simp [Nat.sub_add_cancel hm_pos]
  have hstep_n1 : Tendsto (fun k ↦ dist (x (n k - 1)) (x (n k))) atTop (𝓝 0) := by
    refine (hstep.comp hn1_top).congr' (Eventually.of_forall fun k ↦ ?_)
    have hn_pos : 1 ≤ n k := by have := (hord k).1; omega
    simp [Nat.sub_add_cancel hn_pos]
  have hstep_m : Tendsto (fun k ↦ dist (x (m k)) (x (m k + 1))) atTop (𝓝 0) :=
    hstep.comp hm_top
  have hstep_n : Tendsto (fun k ↦ dist (x (n k)) (x (n k + 1))) atTop (𝓝 0) :=
    hstep.comp hn_top
  have ht_ii : Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (𝓝 ε) := by
    have hup : Tendsto (fun k ↦ dist (x (m k - 1)) (x (m k)) + ε) atTop (𝓝 ε) := by
      simpa using hstep_m1.add (tendsto_const_nhds (x := ε))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hge fun k ↦ ?_
    calc dist (x (m k)) (x (n k))
        ≤ dist (x (m k)) (x (m k - 1)) + dist (x (m k - 1)) (x (n k)) := dist_triangle _ _ _
      _ ≤ dist (x (m k - 1)) (x (m k)) + ε := by
        rw [dist_comm (x (m k)) (x (m k - 1))]; linarith [hlt k]
  have ht_iii : Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k))) atTop (𝓝 ε) := by
    have hlow : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) - dist (x (m k - 1)) (x (m k)))
        atTop (𝓝 ε) := by
      simpa using ht_ii.sub hstep_m1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ (hlt k).le)
    have h1 := dist_triangle (x (m k)) (x (m k - 1)) (x (n k))
    rw [dist_comm (x (m k)) (x (m k - 1))] at h1
    linarith
  have ht_i : Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k + 1))) atTop (𝓝 ε) := by
    have hlow : Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k)) - dist (x (n k)) (x (n k + 1)))
        atTop (𝓝 ε) := by
      simpa using ht_iii.sub hstep_n
    have hup : Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k)) + dist (x (n k)) (x (n k + 1)))
        atTop (𝓝 ε) := by
      simpa using ht_iii.add hstep_n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
    · have h1 := dist_triangle (x (m k - 1)) (x (n k + 1)) (x (n k))
      rw [dist_comm (x (n k + 1)) (x (n k))] at h1
      linarith
    · exact dist_triangle _ _ _
  have ht_iv : Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (𝓝 ε) := by
    have hlow : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) -
        dist (x (m k)) (x (m k + 1)) - dist (x (n k)) (x (n k + 1))) atTop (𝓝 ε) := by
      simpa using (ht_ii.sub hstep_m).sub hstep_n
    have hup : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) +
        dist (x (m k)) (x (m k + 1)) + dist (x (n k)) (x (n k + 1))) atTop (𝓝 ε) := by
      simpa using (ht_ii.add hstep_m).add hstep_n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
    · have h1 := dist_triangle (x (m k)) (x (m k + 1)) (x (n k + 1))
      have h2 := dist_triangle (x (m k)) (x (n k + 1)) (x (n k))
      rw [dist_comm (x (n k + 1)) (x (n k))] at h2
      linarith
    · have h1 := dist_triangle (x (m k + 1)) (x (m k)) (x (n k + 1))
      have h2 := dist_triangle (x (m k)) (x (n k)) (x (n k + 1))
      rw [dist_comm (x (m k + 1)) (x (m k))] at h1
      linarith
  have ht_v : Tendsto (fun k ↦ dist (x (m k)) (x (n k - 1))) atTop (𝓝 ε) := by
    have hlow : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) - dist (x (n k - 1)) (x (n k)))
        atTop (𝓝 ε) := by
      simpa using ht_ii.sub hstep_n1
    have hup : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) + dist (x (n k - 1)) (x (n k)))
        atTop (𝓝 ε) := by
      simpa using ht_ii.add hstep_n1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
    · have h1 := dist_triangle (x (m k)) (x (n k - 1)) (x (n k))
      linarith
    · have h1 := dist_triangle (x (m k)) (x (n k)) (x (n k - 1))
      rw [dist_comm (x (n k)) (x (n k - 1))] at h1
      linarith
  have ht_prev : Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k - 1))) atTop (𝓝 ε) := by
    have hlow : Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k)) - dist (x (n k - 1)) (x (n k)))
        atTop (𝓝 ε) := by
      simpa using ht_iii.sub hstep_n1
    have hup : Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k)) + dist (x (n k - 1)) (x (n k)))
        atTop (𝓝 ε) := by
      simpa using ht_iii.add hstep_n1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
    · have h1 := dist_triangle (x (m k - 1)) (x (n k - 1)) (x (n k))
      linarith
    · have h1 := dist_triangle (x (m k - 1)) (x (n k)) (x (n k - 1))
      rw [dist_comm (x (n k)) (x (n k - 1))] at h1
      linarith
  exact ⟨ε, hε, m, n, hord, hge, hlt, ht_i, ht_ii, ht_iii, ht_iv, ht_v, ht_prev⟩

/-- Normed-space formulation of `exists_subseq_dist_tendsto_five_of_not_cauchySeq` expressing
all consecutive and extracted differences via `‖x _ - x _‖`. -/
theorem exists_subseq_norm_sub_tendsto_five_of_not_cauchySeq {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} (hstep : Tendsto (fun n ↦ ‖x n - x (n + 1)‖) atTop (𝓝 0))
    (hcauchy : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, (∀ k, k < n k ∧ n k < m k) ∧
      (∀ k, ε ≤ ‖x (m k) - x (n k)‖) ∧
      (∀ k, ‖x (m k - 1) - x (n k)‖ < ε) ∧
      Tendsto (fun k ↦ ‖x (m k - 1) - x (n k + 1)‖) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ ‖x (m k) - x (n k)‖) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ ‖x (m k - 1) - x (n k)‖) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ ‖x (m k + 1) - x (n k + 1)‖) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ ‖x (m k) - x (n k - 1)‖) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ ‖x (m k - 1) - x (n k - 1)‖) atTop (𝓝 ε) := by
  simp only [← dist_eq_norm] at hstep ⊢
  exact exists_subseq_dist_tendsto_five_of_not_cauchySeq hstep hcauchy

end CauchyExtraction

section BanachOperatorPair

/-- A pair $(S, f)$ of self-mappings of a subset $M$ of a normed additive group $N$ is a
*Banach operator pair* if at least one of the following holds:
(i) $S(\mathrm{Fix}(f)) \subseteq \mathrm{Fix}(f)$,
(ii) $f(S x) = S x$ for every $x \in \mathrm{Fix}(f)$,
(iii) $f(S x) = S(f x)$ for every $x \in \mathrm{Fix}(f)$, or
(iv) there exists $k \ge 0$ such that $\|S(f x) - f x\| \le k \|f x - x\|$ for all $x \in M$. -/
@[nolint defsWithUnderscore]
def IsBanachOperatorPairOn {N : Type*} [NormedAddCommGroup N]
    (M : Set N) (S f : M → M) : Prop :=
  (S '' fixedPoints f ⊆ fixedPoints f) ∨
    (∀ x ∈ fixedPoints f, f (S x) = S x) ∨
    (∀ x ∈ fixedPoints f, f (S x) = S (f x)) ∨
    (∃ k ≥ (0 : ℝ), ∀ x : M, ‖(S (f x) : N) - (f x : N)‖ ≤ k * ‖(f x : N) - (x : N)‖)

/-- Unfolding identity for `IsBanachOperatorPairOn M S f`. -/
lemma isBanachOperatorPairOn_def {N : Type*} [NormedAddCommGroup N]
    (M : Set N) (S f : M → M) :
    IsBanachOperatorPairOn M S f =
      ((S '' fixedPoints f ⊆ fixedPoints f) ∨
        (∀ x ∈ fixedPoints f, f (S x) = S x) ∨
        (∀ x ∈ fixedPoints f, f (S x) = S (f x)) ∨
        (∃ k ≥ (0 : ℝ), ∀ x : M, ‖(S (f x) : N) - (f x : N)‖ ≤ k * ‖(f x : N) - (x : N)‖)) := by
  rfl

/-- Unfolding characterization of `IsBanachOperatorPairOn M S f`. -/
@[grind =]
lemma isBanachOperatorPairOn_iff {N : Type*} [NormedAddCommGroup N]
    {M : Set N} {S f : M → M} :
    IsBanachOperatorPairOn M S f ↔
      (S '' fixedPoints f ⊆ fixedPoints f) ∨
        (∀ x ∈ fixedPoints f, f (S x) = S x) ∨
        (∀ x ∈ fixedPoints f, f (S x) = S (f x)) ∨
        (∃ k ≥ (0 : ℝ), ∀ x : M, ‖(S (f x) : N) - (f x : N)‖ ≤ k * ‖(f x : N) - (x : N)‖) :=
  Iff.rfl

/-- Equivalence between invariance `(i)` and fixed-point evaluation `(ii)` in
`IsBanachOperatorPairOn`. -/
theorem image_fixedPoints_subset_iff {α : Type*} (S f : α → α) :
    S '' fixedPoints f ⊆ fixedPoints f ↔ ∀ x ∈ fixedPoints f, f (S x) = S x := by
  constructor
  · intro h x hx
    exact h (mem_image_of_mem S hx)
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Clause `(iv)` of `IsBanachOperatorPairOn` implies clause `(i)`. -/
theorem image_fixedPoints_subset_of_norm_bound {N : Type*} [NormedAddCommGroup N]
    {M : Set N} {S f : M → M} {k : ℝ}
    (hk : ∀ x : M, ‖(S (f x) : N) - (f x : N)‖ ≤ k * ‖(f x : N) - (x : N)‖) :
    S '' fixedPoints f ⊆ fixedPoints f := by
  rintro _ ⟨x, hx, rfl⟩
  have hfx : f x = x := hx
  have hbound := hk x
  rw [hfx, sub_self, norm_zero, mul_zero] at hbound
  have hzero : ‖(S x : N) - (x : N)‖ = 0 := le_antisymm hbound (norm_nonneg _)
  have hSx_eq : S x = x := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hzero))
  change f (S x) = S x
  rw [hSx_eq, hfx]

/-- Clause `(i)` of `IsBanachOperatorPairOn` implies clause `(iii)`. -/
theorem commute_on_fixedPoints_of_image_subset {α : Type*} {S f : α → α}
    (h : S '' fixedPoints f ⊆ fixedPoints f) :
    ∀ x ∈ fixedPoints f, f (S x) = S (f x) := fun x hx ↦ by
  have hfx : f x = x := hx
  have hSx : f (S x) = S x := h (mem_image_of_mem S hx)
  rw [hSx, hfx]

/-- Every pair of commuting self-mappings on $M$ forms a Banach operator pair. -/
theorem Commute.isBanachOperatorPairOn {N : Type*} [NormedAddCommGroup N]
    {M : Set N} {S f : M → M} (hcomm : Function.Commute S f) :
    IsBanachOperatorPairOn M S f :=
  isBanachOperatorPairOn_iff.mpr (Or.inr (Or.inr (Or.inl fun x _ ↦ (hcomm x).symm)))

/-- Concrete non-commuting Banach operator pair on $M = [0, \infty) \subset \mathbb{R}$:
$S(x) = x^2$ and $f(x) = x / 2$ satisfy $\mathrm{Fix}(f) = \{0\}$ and $S(0) = 0$. -/
theorem isBanachOperatorPairOn_sq_half :
    IsBanachOperatorPairOn (Ici (0 : ℝ))
      (fun x ↦ ⟨(x : ℝ) ^ 2, sq_nonneg _⟩)
      (fun x ↦ ⟨(x : ℝ) / 2, div_nonneg x.2 zero_le_two⟩) := by
  refine isBanachOperatorPairOn_iff.mpr (Or.inr (Or.inl fun x hx ↦ ?_))
  have hval : (x : ℝ) / 2 = (x : ℝ) := congrArg Subtype.val hx
  have hx0 : (x : ℝ) = 0 := by linarith
  ext
  simp [hx0]

end BanachOperatorPair

section AveragedMap

/-- The Krasnoselskii/Schaefer averaged mapping $f_c(u) = (1 - c) u + c f(u)$ on a real vector
space. -/
@[nolint defsWithUnderscore]
def averagedMap {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (c : ℝ) (f : Z → Z) (u : Z) : Z :=
  (1 - c) • u + c • f u

/-- Unfolding identity for `averagedMap`. -/
lemma averagedMap_def {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (c : ℝ) (f : Z → Z) :
    averagedMap c f = fun u ↦ (1 - c) • u + c • f u := by
  rfl

/-- Evaluation formula for `averagedMap c f u`. -/
@[simp, grind =]
lemma averagedMap_apply {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (c : ℝ) (f : Z → Z) (u : Z) :
    averagedMap c f u = (1 - c) • u + c • f u := by
  rfl

/-- At $c = 0$, the averaged mapping is the identity map. -/
@[simp]
lemma averagedMap_zero {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (f : Z → Z) :
    averagedMap 0 f = id := by
  ext u
  simp [averagedMap]

/-- At $c = 1$, the averaged mapping equals $f$. -/
@[simp]
lemma averagedMap_one {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (f : Z → Z) :
    averagedMap 1 f = f := by
  ext u
  simp [averagedMap]

/-- Displacement identity $u - f_c(u) = c (u - f(u))$. -/
theorem sub_averagedMap {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (c : ℝ) (f : Z → Z) (u : Z) :
    u - averagedMap c f u = c • (u - f u) := by
  rw [averagedMap_apply, sub_smul, one_smul, smul_sub]
  abel

/-- Norm scaling of the displacement $\|u - f_c(u)\| = |c| \cdot \|u - f(u)\|$. -/
theorem norm_sub_averagedMap {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : ℝ) (f : Z → Z) (u : Z) :
    ‖u - averagedMap c f u‖ = |c| * ‖u - f u‖ := by
  rw [sub_averagedMap, norm_smul, Real.norm_eq_abs]

/-- Nonnegative norm scaling $\|u - f_c(u)\| = c \cdot \|u - f(u)\|$ for $c \ge 0$. -/
theorem norm_sub_averagedMap_of_nonneg {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : ℝ} (hc : 0 ≤ c) (f : Z → Z) (u : Z) :
    ‖u - averagedMap c f u‖ = c * ‖u - f u‖ := by
  rw [norm_sub_averagedMap, abs_of_nonneg hc]

/-- When $K$ is convex, $f(K) \subseteq K$, and $c \in [0, 1]$, the averaged mapping $f_c$ maps
$K$ into $K$. -/
theorem averagedMap_mapsTo {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {K : Set Z}
    (hK : Convex ℝ K) {f : Z → Z} (hf : MapsTo f K K) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    MapsTo (averagedMap c f) K K := fun _ hu ↦
  hK hu (hf hu) (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 c)

/-- For $c \ne 0$, fixed points of $f_c$ coincide with fixed points of $f$. -/
theorem isFixedPt_averagedMap_iff {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {c : ℝ}
    (hc : c ≠ 0) (f : Z → Z) (u : Z) :
    IsFixedPt (averagedMap c f) u ↔ IsFixedPt f u := by
  constructor
  · intro hu
    have hzero : u - averagedMap c f u = 0 := sub_eq_zero.mpr hu.symm
    rw [sub_averagedMap] at hzero
    have hdiff : u - f u = 0 := (smul_eq_zero.mp hzero).resolve_left hc
    exact (sub_eq_zero.mp hdiff).symm
  · intro hu
    change (1 - c) • u + c • f u = u
    rw [hu.eq, ← add_smul, sub_add_cancel, one_smul]

/-- For every $c \in (0, 1]$ (in fact any $c > 0$), $\mathrm{Fix}(f_c) = \mathrm{Fix}(f)$. -/
theorem fixedPoints_averagedMap_eq {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {c : ℝ}
    (hc : 0 < c) (f : Z → Z) :
    fixedPoints (averagedMap c f) = fixedPoints f := by
  ext u
  exact isFixedPt_averagedMap_iff hc.ne' f u

/-- Subset restriction of `fixedPoints_averagedMap_eq`: for $c > 0$ and any $K \subseteq Z$,
$K \cap \mathrm{Fix}(f_c) = K \cap \mathrm{Fix}(f)$. -/
theorem inter_fixedPoints_averagedMap_eq {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (K : Set Z)
    {c : ℝ} (hc : 0 < c) (f : Z → Z) :
    K ∩ fixedPoints (averagedMap c f) = K ∩ fixedPoints f := by
  rw [fixedPoints_averagedMap_eq hc]

end AveragedMap

end Papers.arxiv_2506_17806
