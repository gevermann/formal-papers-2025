module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.ExtremalAndFisher
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Extremal ULDP Mechanisms, Compactness, and Universal Degradation

This module formalizes the canonical extremal $(v, \epsilon)$-ULDP output alphabet
$\mathcal{Y}_{\mathrm{P}} \sqcup \mathcal{Y}_{\mathrm{I}}$, extremal ULDP mechanisms and their
characterization and compactness, the Ye–Barg conic-hull representation via staircase vectors, and
Theorem 8 establishing that extremal ULDP mechanisms degrade the class of all $(v, \epsilon)$-ULDP
mechanisms from `arXiv:2509.24173v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_24173.ProtOut`, `Papers.arxiv_2509_24173.InvOut`,
  `Papers.arxiv_2509_24173.ExtremalOut`, `Papers.arxiv_2509_24173.protOutUniv`:
  canonical protected output space $\mathcal{Y}_{\mathrm{P}} = 2^{[v]} \setminus \{\emptyset\}$,
  invertible output space $\mathcal{Y}_{\mathrm{I}} \simeq [v + 1 : w]$, and their disjoint union.
- `Papers.arxiv_2509_24173.sExt`, `Papers.arxiv_2509_24173.extremalULDPMech`,
  `Papers.arxiv_2509_24173.IsExtremalULDPGamma`,
  `Papers.arxiv_2509_24173.isMechanism_extremalULDPMech_iff`,
  `Papers.arxiv_2509_24173.isULDPMechanism_extremalULDPMech`,
  `Papers.arxiv_2509_24173.extremalULDPGammaSet`,
  `Papers.arxiv_2509_24173.extremalULDPSet`,
  `Papers.arxiv_2509_24173.extremalULDPSet_nonempty`,
  `Papers.arxiv_2509_24173.isCompact_extremalULDPSet`:
  extremal $(v, \epsilon)$-ULDP mechanisms, the characterizing parameter condition
  `IsExtremalULDPGamma`, ULDP validity, nonemptiness, and compactness of
  $\mathcal{Q}_{w, v, \epsilon}^{\mathrm{E}}$.
- `Papers.arxiv_2509_24173.staircaseVec`, `Papers.arxiv_2509_24173.exists_conic_staircaseVec`,
  `Papers.arxiv_2509_24173.sensitiveRestrict`,
  `Papers.arxiv_2509_24173.staircaseVec_eq_sExt_add_sum_pointMass`,
  `Papers.arxiv_2509_24173.staircaseVec_eq_exp_neg_sExt_add`:
  staircase vectors, direct proof of Ye–Barg Lemma 12 (conic hull for LDP columns), and exact
  conic decompositions over extended protected staircase vectors and non-sensitive point masses.
- `Papers.arxiv_2509_24173.exists_extremalULDP_degrades`,
  `Papers.arxiv_2509_24173.extremalULDPSet_degrades`:
  Theorem 8 proving $\mathcal{Q}_{w, v, \epsilon}^{\mathrm{E}} \sqsupseteq \mathcal{Q}_{w, v,
  \epsilon}$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Section V-B, Definition 8 (`\label{def:ULDPExtremal}`, lines 597–615) and lines 635–651:
  `ProtOut`, `InvOut`, `ExtremalOut`, `extremalULDPMech`,
  `IsExtremalULDPGamma`, `one_sub_sum_nonneg_of_isExtremalULDPGamma`,
  `isMechanism_extremalULDPMech_iff`, `isULDPMechanism_extremalULDPMech`, `extremalULDPSet`,
  `mem_extremalULDPSet_iff_isMechanism`, `extremalULDPSet_nonempty`,
  `isCompact_extremalULDPGammaSet`, `isCompact_extremalULDPSet`.
- Section V-B, Theorem 8 (`\label{thm:ULDPExtremal}`, lines 640–642) and Appendix C-D
  (`\label{app:proofULDPExtremal}`, lines 1098–1147, including Ye–Barg Lemma 12 at line 1118):
  `staircaseVec`, `exists_conic_staircaseVec`, `sExt`,
  `staircaseVec_eq_sExt_add_sum_pointMass`, `staircaseVec_eq_exp_neg_sExt_add`,
  `exists_extremalULDP_degrades`, `extremalULDPSet_degrades`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2509_24173

/-! ### Section 1: Canonical Extremal Output Space, Definition 8, and Compactness -/

/-- Canonical protected output space $\mathcal{Y}_{\mathrm{P}} = 2^{[v]} \setminus \{\emptyset\}$
for an extremal $(v, \epsilon)$-ULDP mechanism. -/
abbrev ProtOut (v : ℕ) : Type :=
  {y : Finset (Fin v) // y.Nonempty}

/-- Canonical invertible output space $\mathcal{Y}_{\mathrm{I}} \simeq [v + 1 : w]$ consisting
of non-sensitive elements $x \in \mathrm{Fin}\,w$ with $v \le x.1$. -/
abbrev InvOut (w v : ℕ) : Type :=
  {x : Fin w // v ≤ x.1}

/-- Canonical output alphabet $\mathcal{Y}_{\mathrm{P}} \sqcup \mathcal{Y}_{\mathrm{I}}$ of an
extremal $(v, \epsilon)$-ULDP mechanism. -/
abbrev ExtremalOut (w v : ℕ) : Type :=
  ProtOut v ⊕ InvOut w v

/-- The full sensitive set `Finset.univ` viewed in `ProtOut v` when $1 \le v$. -/
def protOutUniv (v : ℕ) (hv : 1 ≤ v) : ProtOut v :=
  ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, hv⟩⟩⟩

/-- Definitional unfolding of `protOutUniv`. -/
lemma protOutUniv_def (v : ℕ) (hv : 1 ≤ v) :
    protOutUniv v hv = ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, hv⟩⟩⟩ := by rfl

/-- Underlying finset of `protOutUniv v hv` is `Finset.univ`. -/
@[simp, grind =]
lemma protOutUniv_val (v : ℕ) (hv : 1 ≤ v) : (protOutUniv v hv).1 = Finset.univ := by rfl

/-- `ProtOut v` is nonempty whenever $1 \le v$. -/
lemma nonempty_protOut {v : ℕ} (hv : 1 ≤ v) : Nonempty (ProtOut v) :=
  ⟨protOutUniv v hv⟩

/-- Extended staircase vector $s^{(y)}$ on $[w]$ associated with $y \in \mathcal{Y}_{\mathrm{P}}$:
equal to $e^\epsilon$ when $x \in y \subseteq [v]$, and $1$ otherwise (including all
$x \in \mathcal{X}_{\mathrm{N}}$). -/
noncomputable def sExt (w v : ℕ) (ε : ℝ) (y : ProtOut v) (x : Fin w) : ℝ :=
  if h : x.1 < v then (if ⟨x.1, h⟩ ∈ y.1 then Real.exp ε else 1) else 1

/-- Definitional unfolding of `sExt`. -/
lemma sExt_def (w v : ℕ) (ε : ℝ) (y : ProtOut v) (x : Fin w) :
    sExt w v ε y x =
      if h : x.1 < v then (if ⟨x.1, h⟩ ∈ y.1 then Real.exp ε else 1) else 1 := by rfl

/-- Evaluation of `sExt`. -/
@[simp, grind =]
lemma sExt_apply (w v : ℕ) (ε : ℝ) (y : ProtOut v) (x : Fin w) :
    sExt w v ε y x =
      if h : x.1 < v then (if ⟨x.1, h⟩ ∈ y.1 then Real.exp ε else 1) else 1 := by rfl

/-- Evaluation of `sExt` on a sensitive input $x.1 < v$. -/
lemma sExt_of_lt {w v : ℕ} (ε : ℝ) (y : ProtOut v) {x : Fin w} (hx : x.1 < v) :
    sExt w v ε y x = if ⟨x.1, hx⟩ ∈ y.1 then Real.exp ε else 1 := by
  simp [sExt_apply, hx]

/-- Evaluation of `sExt` on a non-sensitive input $v \le x.1$. -/
lemma sExt_of_le {w v : ℕ} (ε : ℝ) (y : ProtOut v) {x : Fin w} (hx : v ≤ x.1) :
    sExt w v ε y x = 1 := by
  simp [sExt_apply, Nat.not_lt.mpr hx]

/-- Extremal $(v, \epsilon)$-ULDP transition kernel $Q : \mathrm{Fin}\,w \to
\mathrm{ExtremalOut}\,w\,v \to \mathbb{R}$ induced by parameter $\gamma : \mathrm{ProtOut}\,v \to
\mathbb{R}$. -/
noncomputable def extremalULDPMech (w v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ) :
    Fin w → ExtremalOut w v → ℝ :=
  fun x yOut ↦ match yOut with
    | Sum.inl y =>
        if h : x.1 < v then (if ⟨x.1, h⟩ ∈ y.1 then γ y * Real.exp ε else γ y) else γ y
    | Sum.inr x₀ => if x = x₀.1 then 1 - ∑ y' : ProtOut v, γ y' else 0

/-- Definitional unfolding of `extremalULDPMech`. -/
lemma extremalULDPMech_def (w v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ) :
    extremalULDPMech w v ε γ = fun x yOut ↦ match yOut with
      | Sum.inl y =>
          if h : x.1 < v then (if ⟨x.1, h⟩ ∈ y.1 then γ y * Real.exp ε else γ y) else γ y
      | Sum.inr x₀ => if x = x₀.1 then 1 - ∑ y' : ProtOut v, γ y' else 0 := by rfl

/-- Evaluation of `extremalULDPMech` on a protected output `Sum.inl y`. -/
@[simp, grind =]
lemma extremalULDPMech_apply_inl (w v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ)
    (x : Fin w) (y : ProtOut v) :
    extremalULDPMech w v ε γ x (Sum.inl y) =
      if h : x.1 < v then (if ⟨x.1, h⟩ ∈ y.1 then γ y * Real.exp ε else γ y) else γ y := by
  rfl

/-- Evaluation of `extremalULDPMech` on an invertible output `Sum.inr x₀`. -/
@[simp, grind =]
lemma extremalULDPMech_apply_inr (w v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ)
    (x : Fin w) (x₀ : InvOut w v) :
    extremalULDPMech w v ε γ x (Sum.inr x₀) =
      if x = x₀.1 then 1 - ∑ y' : ProtOut v, γ y' else 0 := by rfl

/-- Relation between protected outputs of `extremalULDPMech` and `sExt`. -/
lemma extremalULDPMech_inl_eq_mul_sExt (w v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ)
    (x : Fin w) (y : ProtOut v) :
    extremalULDPMech w v ε γ x (Sum.inl y) = γ y * sExt w v ε y x := by
  rw [extremalULDPMech_apply_inl, sExt_apply]
  split_ifs <;> ring

/-- Relation between invertible outputs of `extremalULDPMech` and `pointMass`. -/
lemma extremalULDPMech_inr_eq_mul_pointMass (w v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ)
    (x : Fin w) (x₀ : InvOut w v) :
    extremalULDPMech w v ε γ x (Sum.inr x₀) =
      (1 - ∑ y' : ProtOut v, γ y') * pointMass w x₀.1 x := by
  rw [extremalULDPMech_apply_inr, pointMass_apply]
  by_cases h : x = x₀.1 <;> simp [h, eq_comm]

/-- Necessary and sufficient condition on $\gamma : \mathrm{ProtOut}\,v \to \mathbb{R}$ for
`extremalULDPMech w v ε γ` to define a valid extremal $(v, \epsilon)$-ULDP mechanism:
$\gamma \ge 0$ and $\sum_{y \in \mathcal{Y}_{\mathrm{P}}} \gamma(y)(1 + (e^\epsilon - 1)
\mathbbm{1}(x \in y)) = 1$ for all $x \in [v]$. -/
def IsExtremalULDPGamma (_w v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ) : Prop :=
  (∀ y : ProtOut v, 0 ≤ γ y) ∧
    ∀ x : Fin v, ∑ y : ProtOut v, γ y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0) = 1

/-- Definitional unfolding of `IsExtremalULDPGamma`. -/
lemma isExtremalULDPGamma_def (_w v : ℕ) (ε : ℝ) (γ : ProtOut v → ℝ) :
    IsExtremalULDPGamma _w v ε γ =
      ((∀ y : ProtOut v, 0 ≤ γ y) ∧
        ∀ x : Fin v,
          ∑ y : ProtOut v, γ y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0) = 1) := by
  rfl

/-- Characterization of `IsExtremalULDPGamma`. -/
@[simp, grind =]
lemma isExtremalULDPGamma_iff {_w v : ℕ} {ε : ℝ} {γ : ProtOut v → ℝ} :
    IsExtremalULDPGamma _w v ε γ ↔
      (∀ y : ProtOut v, 0 ≤ γ y) ∧
        ∀ x : Fin v,
          ∑ y : ProtOut v, γ y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0) = 1 := by
  rfl

/-- Under `IsExtremalULDPGamma`, $\sum_{y \in \mathcal{Y}_{\mathrm{P}}} \gamma(y) \le 1$ whenever
$1 \le v$ and $0 \le \epsilon$. -/
theorem sum_le_one_of_isExtremalULDPGamma {w v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε)
    {γ : ProtOut v → ℝ} (hγ : IsExtremalULDPGamma w v ε γ) :
    ∑ y : ProtOut v, γ y ≤ 1 := by
  let x₀ : Fin v := ⟨0, hv⟩
  have hsum := hγ.2 x₀
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hle : ∑ y : ProtOut v, γ y ≤
      ∑ y : ProtOut v, γ y * (1 + (Real.exp ε - 1) * if x₀ ∈ y.1 then 1 else 0) :=
    Finset.sum_le_sum fun y _ ↦ le_mul_of_one_le_right (hγ.1 y) (by split_ifs <;> linarith)
  linarith

/-- Under `IsExtremalULDPGamma`, the invertible output mass $1 - \sum_{y'} \gamma(y')$ is
nonnegative whenever $1 \le v$ and $0 \le \epsilon$. -/
theorem one_sub_sum_nonneg_of_isExtremalULDPGamma {w v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε)
    {γ : ProtOut v → ℝ} (hγ : IsExtremalULDPGamma w v ε γ) :
    0 ≤ 1 - ∑ y' : ProtOut v, γ y' :=
  sub_nonneg.mpr (sum_le_one_of_isExtremalULDPGamma hv hε hγ)

private lemma sensitive_row_factor_eq {v : ℕ} (ε : ℝ) (γ : ProtOut v → ℝ)
    (y : ProtOut v) (x : Fin v) :
    γ y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0) =
      if x ∈ y.1 then γ y * Real.exp ε else γ y := by
  split_ifs <;> ring

private lemma sum_invOut_inr_eq_zero {w v : ℕ} (ε : ℝ) (γ : ProtOut v → ℝ) {x : Fin w}
    (hx : x.1 < v) :
    ∑ x₀ : InvOut w v, extremalULDPMech w v ε γ x (Sum.inr x₀) = 0 :=
  Finset.sum_eq_zero fun x₀ _ ↦ by
    have hne : x ≠ x₀.1 := fun heq ↦ by have hx₀ := x₀.2; rw [← heq] at hx₀; omega
    simp [extremalULDPMech_apply_inr, hne]

/-- For $1 \le v < w$ and $0 \le \epsilon$, `extremalULDPMech w v ε γ` is a valid privacy
mechanism if and only if `γ` satisfies `IsExtremalULDPGamma w v ε γ`. -/
theorem isMechanism_extremalULDPMech_iff {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 ≤ ε) {γ : ProtOut v → ℝ} :
    IsMechanism (extremalULDPMech w v ε γ) ↔ IsExtremalULDPGamma w v ε γ := by
  rw [isMechanism_iff]
  constructor
  · rintro ⟨hnonneg, hrow⟩
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · simpa [extremalULDPMech_apply_inl, Nat.lt_irrefl v] using hnonneg ⟨v, hvw⟩ (Sum.inl y)
    · let x' : Fin w := ⟨x.1, lt_trans x.2 hvw⟩
      have hx' : x'.1 < v := x.2
      have hsum := hrow x'
      rw [Fintype.sum_sum_type, sum_invOut_inr_eq_zero ε γ hx', add_zero] at hsum
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans hsum
      simp only [extremalULDPMech_apply_inl, hx', ↓reduceDIte, sensitive_row_factor_eq]
      rfl
  · intro hγ
    refine ⟨fun x yOut ↦ ?_, fun x ↦ ?_⟩
    · cases yOut with
      | inl y =>
        rw [extremalULDPMech_apply_inl]
        split_ifs <;> first | exact mul_nonneg (hγ.1 y) (Real.exp_pos ε).le | exact hγ.1 y
      | inr x₀ =>
        rw [extremalULDPMech_apply_inr]
        split_ifs <;>
          first | exact one_sub_sum_nonneg_of_isExtremalULDPGamma hv hε hγ | exact le_rfl
    · rw [Fintype.sum_sum_type]
      by_cases hx : x.1 < v
      · rw [sum_invOut_inr_eq_zero ε γ hx, add_zero, ← hγ.2 ⟨x.1, hx⟩]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [extremalULDPMech_apply_inl, hx, ↓reduceDIte, sensitive_row_factor_eq]
      · have hinl : ∑ y : ProtOut v, extremalULDPMech w v ε γ x (Sum.inl y) =
            ∑ y : ProtOut v, γ y :=
          Finset.sum_congr rfl fun y _ ↦ by simp [extremalULDPMech_apply_inl, hx]
        let xI : InvOut w v := ⟨x, Nat.le_of_not_lt hx⟩
        have hinr : ∑ x₀ : InvOut w v, extremalULDPMech w v ε γ x (Sum.inr x₀) =
            1 - ∑ y' : ProtOut v, γ y' := by
          have heq : ∀ x₀ : InvOut w v, extremalULDPMech w v ε γ x (Sum.inr x₀) =
              if x₀ = xI then 1 - ∑ y' : ProtOut v, γ y' else 0 := fun x₀ ↦ by
            by_cases h : x₀ = xI
            · subst h; simp [xI]
            · have hne : x ≠ x₀.1 := fun h1 ↦ h (Subtype.ext h1.symm)
              simp [h, hne]
          rw [Finset.sum_congr rfl fun x₀ _ ↦ heq x₀]
          simp
        rw [hinl, hinr, add_sub_cancel]

/-- Every valid extremal mechanism induced by `IsExtremalULDPGamma` is a $(v, \epsilon)$-ULDP
mechanism. -/
theorem isULDPMechanism_extremalULDPMech {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 ≤ ε) {γ : ProtOut v → ℝ} (hγ : IsExtremalULDPGamma w v ε γ) :
    IsULDPMechanism w v ε (extremalULDPMech w v ε γ) := by
  have hmech := (isMechanism_extremalULDPMech_iff hv hvw hε).mpr hγ
  refine isULDPMechanism_of_support_partition hmech
    (Set.range (Sum.inl : ProtOut v → ExtremalOut w v))
    (Set.range (Sum.inr : InvOut w v → ExtremalOut w v)) ?_ ?_ ?_ ?_
  · rw [Set.disjoint_left]; rintro _ ⟨y, rfl⟩ ⟨x₀, h⟩; cases h
  · ext yOut; cases yOut <;> simp
  · rintro x x' _ ⟨y, rfl⟩
    have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have hupper : extremalULDPMech w v ε γ x (Sum.inl y) ≤ Real.exp ε * γ y := by
      rw [extremalULDPMech_apply_inl]
      split_ifs <;> first | exact (mul_comm _ _).le | exact le_mul_of_one_le_left (hγ.1 y) hexp
    have hlower : γ y ≤ extremalULDPMech w v ε γ x' (Sum.inl y) := by
      rw [extremalULDPMech_apply_inl]
      split_ifs <;> first | exact le_mul_of_one_le_right (hγ.1 y) hexp | exact le_rfl
    exact hupper.trans (mul_le_mul_of_nonneg_left hlower (Real.exp_pos ε).le)
  · rintro _ ⟨x₀, rfl⟩ hx
    rcases mem_mechSupport_iff.mp hx with ⟨x₁, hx₁⟩
    rw [extremalULDPMech_apply_inr] at hx₁
    split_ifs at hx₁ with heq
    · exact ⟨x₀.1, x₀.2, by simp [hx₁], fun x' hx' ↦ by simp [hx']⟩
    · exact absurd hx₁ (lt_irrefl 0)

/-- Set of parameter vectors $\gamma : \mathrm{ProtOut}\,v \to \mathbb{R}$ satisfying
`IsExtremalULDPGamma w v ε γ`. -/
def extremalULDPGammaSet (w v : ℕ) (ε : ℝ) : Set (ProtOut v → ℝ) :=
  {γ | IsExtremalULDPGamma w v ε γ}

/-- Definitional unfolding of `extremalULDPGammaSet`. -/
lemma extremalULDPGammaSet_def (w v : ℕ) (ε : ℝ) :
    extremalULDPGammaSet w v ε = {γ | IsExtremalULDPGamma w v ε γ} := by rfl

/-- Membership in `extremalULDPGammaSet`. -/
@[simp, grind =]
lemma mem_extremalULDPGammaSet_iff {w v : ℕ} {ε : ℝ} {γ : ProtOut v → ℝ} :
    γ ∈ extremalULDPGammaSet w v ε ↔ IsExtremalULDPGamma w v ε γ := by rfl

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ t, f i a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Compactness of the parameter set `{γ | IsExtremalULDPGamma w v ε γ}` for $1 \le v$ and
$0 \le \epsilon$. -/
theorem isCompact_extremalULDPGammaSet {w v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε) :
    IsCompact (extremalULDPGammaSet w v ε) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : ProtOut v ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : extremalULDPGammaSet w v ε ⊆
      Set.pi Set.univ (fun _ : ProtOut v ↦ Set.Icc (0 : ℝ) 1) := fun γ hγ y _ ↦ by
    rw [mem_extremalULDPGammaSet_iff] at hγ
    exact ⟨hγ.1 y, (Finset.single_le_sum (fun y' _ ↦ hγ.1 y') (Finset.mem_univ y)).trans
      (sum_le_one_of_isExtremalULDPGamma hv hε hγ)⟩
  have hclosed : IsClosed (extremalULDPGammaSet w v ε) := by
    have heq : extremalULDPGammaSet w v ε =
        (⋂ y : ProtOut v, {γ : ProtOut v → ℝ | 0 ≤ γ y}) ∩
          ⋂ x : Fin v, {γ : ProtOut v → ℝ |
            ∑ y : ProtOut v, γ y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0) = 1} := by
      ext γ; simp [extremalULDPGammaSet, IsExtremalULDPGamma]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_apply y))
      (isClosed_iInter fun x ↦ isClosed_eq (continuous_sum_finset Finset.univ fun y _ ↦
        (continuous_apply y).mul continuous_const) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- The set $\mathcal{Q}_{w, v, \epsilon}^{\mathrm{E}}$ of all extremal $(v, \epsilon)$-ULDP
mechanisms (Definition 8). -/
def extremalULDPSet (w v : ℕ) (ε : ℝ) : Set (Fin w → ExtremalOut w v → ℝ) :=
  {Q | ∃ γ : ProtOut v → ℝ, IsExtremalULDPGamma w v ε γ ∧ Q = extremalULDPMech w v ε γ}

/-- Definitional unfolding of `extremalULDPSet`. -/
lemma extremalULDPSet_def (w v : ℕ) (ε : ℝ) :
    extremalULDPSet w v ε =
      {Q | ∃ γ : ProtOut v → ℝ, IsExtremalULDPGamma w v ε γ ∧ Q = extremalULDPMech w v ε γ} := by
  rfl

/-- Membership characterization for `extremalULDPSet`. -/
@[simp, grind =]
lemma mem_extremalULDPSet_iff {w v : ℕ} {ε : ℝ} {Q : Fin w → ExtremalOut w v → ℝ} :
    Q ∈ extremalULDPSet w v ε ↔
      ∃ γ : ProtOut v → ℝ, IsExtremalULDPGamma w v ε γ ∧ Q = extremalULDPMech w v ε γ := by rfl

/-- Equivalence between `extremalULDPSet w v ε` and Definition 8 (`def:ULDPExtremal`) for
$1 \le v < w$ and $0 \le \epsilon$. -/
theorem mem_extremalULDPSet_iff_isMechanism {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 ≤ ε) {Q : Fin w → ExtremalOut w v → ℝ} :
    Q ∈ extremalULDPSet w v ε ↔
      IsMechanism Q ∧ ∃ γ : ProtOut v → ℝ, (∀ y, 0 ≤ γ y) ∧ Q = extremalULDPMech w v ε γ := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨(isMechanism_extremalULDPMech_iff hv hvw hε).mpr hγ, γ, hγ.1, rfl⟩
  · rintro ⟨hmech, γ, _, rfl⟩
    exact ⟨γ, (isMechanism_extremalULDPMech_iff hv hvw hε).mp hmech, rfl⟩

/-- Every mechanism in `extremalULDPSet w v ε` is a valid privacy mechanism when $1 \le v < w$
and $0 \le \epsilon$. -/
lemma isMechanism_of_mem_extremalULDPSet {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 ≤ ε) {Q : Fin w → ExtremalOut w v → ℝ} (hQ : Q ∈ extremalULDPSet w v ε) :
    IsMechanism Q := by
  rcases hQ with ⟨γ, hγ, rfl⟩
  exact (isMechanism_extremalULDPMech_iff hv hvw hε).mpr hγ

/-- Every mechanism in `extremalULDPSet w v ε` is a $(v, \epsilon)$-ULDP mechanism when
$1 \le v < w$ and $0 \le \epsilon$. -/
lemma isULDPMechanism_of_mem_extremalULDPSet {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 ≤ ε) {Q : Fin w → ExtremalOut w v → ℝ} (hQ : Q ∈ extremalULDPSet w v ε) :
    IsULDPMechanism w v ε Q := by
  rcases hQ with ⟨γ, hγ, rfl⟩
  exact isULDPMechanism_extremalULDPMech hv hvw hε hγ

/-- Nonemptiness of `extremalULDPSet w v ε` for $1 \le v$. -/
theorem extremalULDPSet_nonempty {w v : ℕ} (hv : 1 ≤ v) (ε : ℝ) :
    (extremalULDPSet w v ε).Nonempty := by
  let yU : ProtOut v := protOutUniv v hv
  let γ : ProtOut v → ℝ := fun y ↦ if y = yU then Real.exp (-ε) else 0
  refine ⟨extremalULDPMech w v ε γ, γ, ⟨fun y ↦ ?_, fun x ↦ ?_⟩, rfl⟩
  · dsimp [γ]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  · have hterm : ∀ y : ProtOut v,
        γ y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0) =
          if y = yU then 1 else 0 := fun y ↦ by
      dsimp [γ]
      split_ifs with hy hx
      · rw [Real.exp_neg]; field_simp [(Real.exp_pos ε).ne']; ring
      · subst hy; exact absurd (Finset.mem_univ x) hx
      · exact zero_mul _
      · exact zero_mul _
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
    simp

/-- Continuity of the parameterization `γ ↦ extremalULDPMech w v ε γ`. -/
lemma continuous_extremalULDPMech (w v : ℕ) (ε : ℝ) :
    Continuous (extremalULDPMech w v ε) := by
  refine continuous_pi fun x ↦ continuous_pi fun yOut ↦ ?_
  cases yOut with
  | inl y =>
    simp_rw [extremalULDPMech_apply_inl]
    split_ifs <;>
      first | exact (continuous_apply y).mul continuous_const | exact continuous_apply y
  | inr x₀ =>
    simp_rw [extremalULDPMech_apply_inr]
    split_ifs
    · exact continuous_const.sub
        (continuous_sum_finset Finset.univ fun y' _ ↦ continuous_apply y')
    · exact continuous_const

/-- Compactness of the set $\mathcal{Q}_{w, v, \epsilon}^{\mathrm{E}}$ of extremal
$(v, \epsilon)$-ULDP mechanisms for $1 \le v$ and $0 \le \epsilon$. -/
theorem isCompact_extremalULDPSet {w v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε : 0 ≤ ε) :
    IsCompact (extremalULDPSet w v ε) := by
  have himg : extremalULDPSet w v ε =
      (extremalULDPMech w v ε) '' (extremalULDPGammaSet w v ε) := by
    ext Q
    simp only [Set.mem_image, mem_extremalULDPGammaSet_iff, mem_extremalULDPSet_iff]
    exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, h.symm⟩, fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, h.symm⟩⟩
  rw [himg]
  exact (isCompact_extremalULDPGammaSet hv hε).image (continuous_extremalULDPMech w v ε)

/-! ### Section 2: Ye–Barg Lemma 12 and Staircase Vector Conic Decompositions -/

/-- Staircase vector $s^{(z)} \in \{1, e^\epsilon\}^w$ for $z \subseteq [w]$, taking value
$e^\epsilon$ on $z$ and $1$ off $z$. -/
noncomputable def staircaseVec (w : ℕ) (ε : ℝ) (z : Finset (Fin w)) (x : Fin w) : ℝ :=
  if x ∈ z then Real.exp ε else 1

/-- Definitional unfolding of `staircaseVec`. -/
lemma staircaseVec_def (w : ℕ) (ε : ℝ) (z : Finset (Fin w)) (x : Fin w) :
    staircaseVec w ε z x = if x ∈ z then Real.exp ε else 1 := by rfl

/-- Evaluation of `staircaseVec`. -/
@[simp, grind =]
lemma staircaseVec_apply (w : ℕ) (ε : ℝ) (z : Finset (Fin w)) (x : Fin w) :
    staircaseVec w ε z x = if x ∈ z then Real.exp ε else 1 := by rfl

private lemma sum_ite_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (c : ℝ) (f : ι → ℝ) :
    ∑ i : ι, (if i = a then c else 0) * f i = c * f a := by
  simp [ite_mul]

private lemma exists_conic_staircaseVec_aux {w : ℕ} (hw : 1 ≤ w) {ε : ℝ} (hε : 0 < ε) :
    ∀ n : ℕ, ∀ q : Fin w → ℝ,
      (Finset.univ.image q).card ≤ n →
      (∀ x : Fin w, 0 ≤ q x) →
      (∀ x x' : Fin w, q x ≤ Real.exp ε * q x') →
      ∃ c : Finset (Fin w) → ℝ,
        (∀ z : Finset (Fin w), 0 ≤ c z) ∧
        ∀ x : Fin w, q x = ∑ z : Finset (Fin w), c z * staircaseVec w ε z x
  | n, q, hcard, hq_nonneg, hq_le => by
    let x₀ : Fin w := ⟨0, hw⟩
    let S : Finset ℝ := Finset.univ.image q
    by_cases hS1 : S.card ≤ 1
    · refine ⟨fun z ↦ if z = ∅ then q x₀ else 0, fun z ↦ ?_, fun x ↦ ?_⟩
      · dsimp; split_ifs <;> [exact hq_nonneg x₀; exact le_rfl]
      · have hqx : q x = q x₀ := Finset.card_le_one.mp hS1 (q x)
          (Finset.mem_image_of_mem q (Finset.mem_univ x))
          (q x₀) (Finset.mem_image_of_mem q (Finset.mem_univ x₀))
        rw [sum_ite_eq_mul ∅ (q x₀)]
        simp [staircaseVec_apply, hqx]
    · have hn0 : 1 < S.card := Nat.lt_of_not_ge hS1
      cases n with
      | zero => change 1 < (Finset.univ.image q).card at hn0; omega
      | succ n =>
        obtain ⟨xm, _, hm_le⟩ := Finset.exists_min_image Finset.univ q ⟨x₀, Finset.mem_univ x₀⟩
        let m : ℝ := q xm
        let A : Finset (Fin w) := Finset.univ.filter (fun x ↦ m < q x)
        have hAne : A.Nonempty := by
          by_contra hAe
          rw [Finset.not_nonempty_iff_eq_empty] at hAe
          have hsub : S ⊆ {m} := fun r hrS ↦ by
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hrS
            rw [Finset.mem_singleton]
            by_contra hne
            have hxA : x ∈ A := Finset.mem_filter.mpr
              ⟨Finset.mem_univ x, lt_of_le_of_ne (hm_le x (Finset.mem_univ x)) (Ne.symm hne)⟩
            rw [hAe] at hxA
            exact Finset.notMem_empty x hxA
          have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (Finset.card_singleton m).le
          omega
        obtain ⟨xM₂, hxM₂A, hM₂_le⟩ := Finset.exists_min_image A q hAne
        let M₂ : ℝ := q xM₂
        have hm_lt_M₂ : m < M₂ := (Finset.mem_filter.mp hxM₂A).2
        have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
        let lam : ℝ := (M₂ - m) / (Real.exp ε - 1)
        have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hm_lt_M₂) hexp_sub
        have hlam_eq : M₂ - m = lam * (Real.exp ε - 1) :=
          (div_mul_cancel₀ (M₂ - m) hexp_sub.ne').symm
        have hm_lam_eq : m - lam = M₂ - lam * Real.exp ε := by linarith
        have hM₂_le_exp : M₂ ≤ Real.exp ε * m := hq_le xM₂ xm
        have hm_lam_nonneg : 0 ≤ m - lam :=
          sub_nonneg.mpr ((div_le_iff₀ hexp_sub).mpr (by linarith))
        let q' : Fin w → ℝ := fun x ↦ q x - lam * staircaseVec w ε A x
        have hq_not : ∀ x, x ∉ A → q x = m := fun x hx ↦
          le_antisymm (not_lt.mp fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
            (hm_le x (Finset.mem_univ x))
        have hq'_ge : ∀ x : Fin w, m - lam ≤ q' x := fun x ↦ by
          dsimp [q']
          by_cases hx : x ∈ A
          · simp only [staircaseVec_apply, hx, ↓reduceIte]; linarith [hM₂_le x hx]
          · simp [staircaseVec_apply, hx, hq_not x hx]
        have hq'_le_exp : ∀ x : Fin w, q' x ≤ Real.exp ε * (m - lam) := fun x ↦ by
          dsimp [q']
          by_cases hx : x ∈ A
          · simp only [staircaseVec_apply, hx, ↓reduceIte]; linarith [hq_le x xm]
          · simp only [staircaseVec_apply, hx, ↓reduceIte, hq_not x hx, mul_one]
            exact le_mul_of_one_le_left hm_lam_nonneg (Real.one_le_exp hε.le)
        let f : ℝ → ℝ := fun r ↦ if r ≤ m then r - lam else r - lam * Real.exp ε
        have hq'_eq_comp : ∀ x : Fin w, q' x = f (q x) := fun x ↦ by
          dsimp [q', f]
          by_cases hx : x ∈ A
          · simp [staircaseVec_apply, hx, not_le.mpr (Finset.mem_filter.mp hx).2]
          · simp [staircaseVec_apply, hx, hq_not x hx]
        have himg_eq : Finset.univ.image q' = (S.erase M₂).image f := by
          have h1 : Finset.univ.image q' = S.image f := by
            dsimp [S]; rw [Finset.image_image]; exact Finset.image_congr fun x _ ↦ hq'_eq_comp x
          rw [h1]
          refine Finset.Subset.antisymm ?_ (Finset.image_subset_image (Finset.erase_subset M₂ S))
          intro y hyS
          obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hyS
          by_cases hrM₂ : r = M₂
          · subst hrM₂
            have hm_mem : m ∈ S.erase M₂ := Finset.mem_erase.mpr
              ⟨hm_lt_M₂.ne, Finset.mem_image_of_mem q (Finset.mem_univ xm)⟩
            exact Finset.mem_image.mpr
              ⟨m, hm_mem, by simp [f, not_le.mpr hm_lt_M₂, hm_lam_eq]⟩
          · exact Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrM₂, hrS⟩, rfl⟩
        have hcard' : (Finset.univ.image q').card ≤ n := by
          rw [himg_eq]
          have hM₂S : M₂ ∈ S := Finset.mem_image_of_mem q (Finset.mem_univ xM₂)
          have hlt : (S.erase M₂).card < S.card := Finset.card_erase_lt_of_mem hM₂S
          exact Finset.card_image_le.trans (Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hcard))
        obtain ⟨c', hc'_nonneg, hc'_eq⟩ := exists_conic_staircaseVec_aux hw hε n q' hcard'
          (fun x ↦ hm_lam_nonneg.trans (hq'_ge x))
          (fun x x' ↦ (hq'_le_exp x).trans
            (mul_le_mul_of_nonneg_left (hq'_ge x') (Real.exp_pos ε).le))
        refine ⟨fun z ↦ c' z + if z = A then lam else 0, fun z ↦ ?_, fun x ↦ ?_⟩
        · dsimp; split_ifs
          · exact add_nonneg (hc'_nonneg z) hlam_pos.le
          · simpa using hc'_nonneg z
        · simp_rw [add_mul]
          rw [Finset.sum_add_distrib, sum_ite_eq_mul A lam, ← hc'_eq x]
          dsimp [q']; ring

/-- **Ye–Barg Lemma 12**: for $1 \le w$ and $\epsilon > 0$, any nonnegative vector
$q \in \mathbb{R}_{\ge 0}^w$ satisfying $q_x \le e^\epsilon q_{x'}$ for all $x, x' \in [w]$ lies
in the conic hull of the staircase vectors $\{s^{(z)} : z \subseteq [w]\}$. -/
theorem exists_conic_staircaseVec {w : ℕ} (hw : 1 ≤ w) {ε : ℝ} (hε : 0 < ε) (q : Fin w → ℝ)
    (hq_nonneg : ∀ x : Fin w, 0 ≤ q x) (hq_le : ∀ x x' : Fin w, q x ≤ Real.exp ε * q x') :
    ∃ c : Finset (Fin w) → ℝ,
      (∀ z : Finset (Fin w), 0 ≤ c z) ∧
      ∀ x : Fin w, q x = ∑ z : Finset (Fin w), c z * staircaseVec w ε z x :=
  exists_conic_staircaseVec_aux hw hε _ q le_rfl hq_nonneg hq_le

/-- Restriction $z \cap [v]$ of a subset $z \subseteq [w]$ meeting $\mathcal{X}_{\mathrm{S}}$
to `ProtOut v`. -/
def sensitiveRestrict {w v : ℕ} (hvw : v ≤ w) (z : Finset (Fin w)) (hz : ∃ x ∈ z, x.1 < v) :
    ProtOut v :=
  ⟨Finset.univ.filter (fun i : Fin v ↦ (⟨i.1, lt_of_lt_of_le i.2 hvw⟩ : Fin w) ∈ z), by
    rcases hz with ⟨x₀, hx₀z, hx₀v⟩
    exact ⟨⟨x₀.1, hx₀v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx₀z⟩⟩⟩

/-- Membership characterization for `sensitiveRestrict`. -/
@[simp, grind =]
lemma mem_sensitiveRestrict_iff {w v : ℕ} (hvw : v ≤ w) (z : Finset (Fin w))
    (hz : ∃ x ∈ z, x.1 < v) (i : Fin v) :
    i ∈ (sensitiveRestrict hvw z hz).1 ↔ (⟨i.1, lt_of_lt_of_le i.2 hvw⟩ : Fin w) ∈ z := by
  simp [sensitiveRestrict]

private lemma sum_pointMass_eq {w : ℕ} (S : Finset (Fin w)) (x : Fin w) :
    ∑ x₀ ∈ S, pointMass w x₀ x = if x ∈ S then 1 else 0 := by
  classical
  simp [pointMass_apply, Finset.sum_ite_eq']

/-- First staircase conic decomposition (Appendix C-D, eq. (74)): if
$z \cap \mathcal{X}_{\mathrm{S}} \neq \emptyset$, then
$s^{(z)} = s^{(z \cap \mathcal{X}_{\mathrm{S}})} + (e^\epsilon - 1)
\sum_{x_0 \in \mathcal{X}_{\mathrm{N}} \cap z} \delta^{(x_0; w)}$. -/
theorem staircaseVec_eq_sExt_add_sum_pointMass {w v : ℕ} (hvw : v ≤ w) (ε : ℝ)
    {z : Finset (Fin w)} (hz : ∃ x ∈ z, x.1 < v) (x : Fin w) :
    staircaseVec w ε z x = sExt w v ε (sensitiveRestrict hvw z hz) x +
      (Real.exp ε - 1) * ∑ x₀ ∈ nonSensitiveSet w v ∩ z, pointMass w x₀ x := by
  rw [staircaseVec_apply, sExt_apply, sum_pointMass_eq]
  by_cases hx : x.1 < v
  · simp [hx, Finset.mem_inter, Nat.not_le.mpr hx]
  · have hns : x ∈ nonSensitiveSet w v := mem_nonSensitiveSet_iff.mpr (Nat.le_of_not_lt hx)
    simp only [hx, ↓reduceDIte]
    by_cases hxz : x ∈ z
    · simp [hxz, Finset.mem_inter.mpr ⟨hns, hxz⟩]
    · simp [hxz, Finset.mem_inter]

/-- Second staircase conic decomposition (Appendix C-D, eq. (75)): if
$z \cap \mathcal{X}_{\mathrm{S}} = \emptyset$, then
$s^{(z)} = e^{-\epsilon} s^{(\mathcal{X}_{\mathrm{S}})} +
(e^\epsilon - e^{-\epsilon}) \sum_{x_0 \in \mathcal{X}_{\mathrm{N}} \cap z} \delta^{(x_0; w)} +
(1 - e^{-\epsilon}) \sum_{x_0 \in \mathcal{X}_{\mathrm{N}} \setminus z} \delta^{(x_0; w)}$. -/
theorem staircaseVec_eq_exp_neg_sExt_add {w v : ℕ} (hv : 1 ≤ v) (ε : ℝ)
    {z : Finset (Fin w)} (hz : ∀ x ∈ z, v ≤ x.1) (x : Fin w) :
    staircaseVec w ε z x = Real.exp (-ε) * sExt w v ε (protOutUniv v hv) x +
      (Real.exp ε - Real.exp (-ε)) * ∑ x₀ ∈ nonSensitiveSet w v ∩ z, pointMass w x₀ x +
      (1 - Real.exp (-ε)) * ∑ x₀ ∈ nonSensitiveSet w v \ z, pointMass w x₀ x := by
  rw [staircaseVec_apply, sExt_apply, sum_pointMass_eq, sum_pointMass_eq]
  by_cases hx : x.1 < v
  · have hxz : x ∉ z := fun h ↦ absurd (hz x h) (Nat.not_le.mpr hx)
    simp only [hxz, ↓reduceIte, hx, ↓reduceDIte, protOutUniv_val, Finset.mem_univ,
      Finset.mem_inter, Finset.mem_sdiff, mem_nonSensitiveSet_iff, Nat.not_le.mpr hx,
      false_and, mul_zero, add_zero, Real.exp_neg]
    exact (inv_mul_cancel₀ (Real.exp_pos ε).ne').symm
  · have hns : x ∈ nonSensitiveSet w v := mem_nonSensitiveSet_iff.mpr (Nat.le_of_not_lt hx)
    simp only [hx, ↓reduceDIte, mul_one]
    by_cases hxz : x ∈ z
    · simp only [hxz, ↓reduceIte, Finset.mem_inter.mpr ⟨hns, hxz⟩, Finset.mem_sdiff,
        not_true_eq_false, and_false, mul_one, mul_zero, add_zero]
      ring
    · simp only [hxz, ↓reduceIte, Finset.mem_inter, and_false, Finset.mem_sdiff.mpr ⟨hns, hxz⟩,
        mul_zero, mul_one, add_zero]
      ring

/-! ### Section 3: Theorem 8 — Extremal ULDP Mechanisms Degrade All ULDP Mechanisms -/

private lemma sum_invOut_mul_pointMass {w v : ℕ} (f : InvOut w v → ℝ) (x : Fin w) :
    ∑ x₀ : InvOut w v, f x₀ * pointMass w x₀.1 x =
      if h : v ≤ x.1 then f ⟨x, h⟩ else 0 := by
  classical
  by_cases h : v ≤ x.1
  · let xI : InvOut w v := ⟨x, h⟩
    have hterm : ∀ x₀ : InvOut w v, f x₀ * pointMass w x₀.1 x = if x₀ = xI then f xI else 0 :=
        fun x₀ ↦ by
      by_cases h0 : x₀ = xI
      · subst h0; simp [xI]
      · have hne : x₀.1 ≠ x := fun h1 ↦ h0 (Subtype.ext h1)
        simp [h0, hne]
    rw [Finset.sum_congr rfl fun x₀ _ ↦ hterm x₀]
    simp [h, xI]
  · simp only [h, ↓reduceDIte]
    exact Finset.sum_eq_zero fun x₀ _ ↦
      mul_eq_zero_of_right _ (pointMass_of_ne w fun heq ↦ h (heq ▸ x₀.2))

private lemma exists_col_conic_decomp {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    {Ytilde : Type*} [Fintype Ytilde] {Qtilde : Fin w → Ytilde → ℝ}
    (hQt : IsULDPMechanism w v ε Qtilde) (yt : Ytilde) :
    ∃ (γc : ProtOut v → ℝ) (uc : InvOut w v → ℝ),
      (∀ y, 0 ≤ γc y) ∧
      (∀ x₀, 0 ≤ uc x₀) ∧
      ∀ x : Fin w, Qtilde x yt =
        (∑ y : ProtOut v, γc y * sExt w v ε y x) +
          ∑ x₀ : InvOut w v, uc x₀ * pointMass w x₀.1 x := by
  classical
  rw [isULDPMechanism_def] at hQt
  rcases hQt with ⟨YP, YI, hQtW⟩
  rw [isULDPMechanismWith_def] at hQtW
  rcases hQtW with ⟨hmech, _, hunion, hP, hI⟩
  by_cases hyt : yt ∈ YP
  · obtain ⟨c, hc_nonneg, hc_eq⟩ := exists_conic_staircaseVec (by omega : 1 ≤ w) hε
      (fun x ↦ Qtilde x yt) (fun x ↦ hmech.nonneg x yt) (fun x x' ↦ hP x x' yt hyt)
    let isSens (z : Finset (Fin w)) : Prop := ∃ x ∈ z, x.1 < v
    let γz (z : Finset (Fin w)) (y : ProtOut v) : ℝ :=
      if hz : isSens z then (if y = sensitiveRestrict hvw.le z hz then c z else 0)
      else (if y = protOutUniv v hv then c z * Real.exp (-ε) else 0)
    let uz (z : Finset (Fin w)) (x₀ : InvOut w v) : ℝ :=
      if isSens z then (if x₀.1 ∈ z then c z * (Real.exp ε - 1) else 0)
      else (if x₀.1 ∈ z then c z * (Real.exp ε - Real.exp (-ε)) else c z * (1 - Real.exp (-ε)))
    refine ⟨fun y ↦ ∑ z, γz z y, fun x₀ ↦ ∑ z, uz z x₀, fun y ↦ Finset.sum_nonneg fun z _ ↦ by
        dsimp [γz]; split_ifs <;> first | exact hc_nonneg z | exact le_rfl |
          exact mul_nonneg (hc_nonneg z) (Real.exp_pos _).le,
      fun x₀ ↦ Finset.sum_nonneg fun z _ ↦ by
        dsimp [uz]
        have h1 : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_lt_exp_iff.mpr hε).le
        have h2 : 0 ≤ Real.exp ε - Real.exp (-ε) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        have h3 : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        split_ifs <;> first | exact mul_nonneg (hc_nonneg z) h1 | exact le_rfl |
          exact mul_nonneg (hc_nonneg z) h2 | exact mul_nonneg (hc_nonneg z) h3,
      fun x ↦ ?_⟩
    rw [hc_eq x]
    have hz_id : ∀ z : Finset (Fin w),
        c z * staircaseVec w ε z x =
          (∑ y : ProtOut v, γz z y * sExt w v ε y x) +
            ∑ x₀ : InvOut w v, uz z x₀ * pointMass w x₀.1 x := fun z ↦ by
      rw [sum_invOut_mul_pointMass]
      by_cases hz : isSens z
      · rw [staircaseVec_eq_sExt_add_sum_pointMass hvw.le ε hz x, sum_pointMass_eq, mul_add]
        have hsum1 : ∑ y : ProtOut v, γz z y * sExt w v ε y x =
            c z * sExt w v ε (sensitiveRestrict hvw.le z hz) x := by
          simp only [γz, hz, ↓reduceDIte, sum_ite_eq_mul]
        rw [hsum1]
        by_cases hx : v ≤ x.1
        · simp [uz, hz, hx, mem_nonSensitiveSet_iff.mpr hx]
        · simp [hx, Finset.mem_inter, Nat.lt_of_not_le hx]
      · have hns : ∀ x' ∈ z, v ≤ x'.1 := fun x' hx' ↦ Nat.le_of_not_lt fun hlt ↦ hz ⟨x', hx', hlt⟩
        rw [staircaseVec_eq_exp_neg_sExt_add hv ε hns x, sum_pointMass_eq, sum_pointMass_eq,
          mul_add, mul_add]
        have hsum1 : ∑ y : ProtOut v, γz z y * sExt w v ε y x =
            c z * (Real.exp (-ε) * sExt w v ε (protOutUniv v hv) x) := by
          simp only [γz, hz, ↓reduceDIte, sum_ite_eq_mul, mul_assoc]
        rw [hsum1]
        by_cases hx : v ≤ x.1
        · simp [uz, hz, hx, mem_nonSensitiveSet_iff.mpr hx]; split_ifs <;> ring
        · simp [hx, Finset.mem_inter, Finset.mem_sdiff, Nat.lt_of_not_le hx]
    simp_rw [hz_id, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.sum_comm] <;>
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  · have hyI : yt ∈ YI := (by rw [hunion]; trivial : yt ∈ YP ∪ YI).resolve_left hyt
    obtain ⟨x₀, hx₀ns, hpos, hzero⟩ := hI yt hyI
    have hx₀v : v ≤ x₀.1 := by simpa [Set.mem_ofPred_eq, not_lt] using hx₀ns
    let xI : InvOut w v := ⟨x₀, hx₀v⟩
    refine ⟨0, fun x₁ ↦ if x₁ = xI then Qtilde x₀ yt else 0,
      fun _ ↦ le_rfl, fun x₁ ↦ by dsimp; split_ifs <;> [exact hpos.le; exact le_rfl], fun x ↦ ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, sum_invOut_mul_pointMass]
    by_cases hx : v ≤ x.1
    · simp only [hx, ↓reduceDIte]
      by_cases hxx₀ : x = x₀
      · subst hxx₀; simp [xI]
      · have hne : (⟨x, hx⟩ : InvOut w v) ≠ xI := fun h ↦ hxx₀ (congrArg Subtype.val h)
        simp [hne, hzero x hxx₀]
    · simp only [hx, ↓reduceDIte]
      exact hzero x fun h ↦ hx (h ▸ hx₀v)

/-- **Theorem 8 (`thm:ULDPExtremal`)**: for every $1 \le v < w$, $\epsilon > 0$, and every
$(v, \epsilon)$-ULDP mechanism $\tilde{Q} : \mathrm{Fin}\,w \to \tilde{Y} \to \mathbb{R}$, there
exists $\gamma : \mathrm{ProtOut}\,v \to \mathbb{R}$ satisfying `IsExtremalULDPGamma w v ε γ` such
that `extremalULDPMech w v ε γ` statistically degrades $\tilde{Q}$. -/
theorem exists_extremalULDP_degrades {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    {Ytilde : Type*} [Fintype Ytilde] {Qtilde : Fin w → Ytilde → ℝ}
    (hQt : IsULDPMechanism w v ε Qtilde) :
    ∃ γ : ProtOut v → ℝ, IsExtremalULDPGamma w v ε γ ∧
      Degrades (extremalULDPMech w v ε γ) Qtilde := by
  classical
  have hcol : ∀ yt : Ytilde, ∃ p : (ProtOut v → ℝ) × (InvOut w v → ℝ),
      (∀ y, 0 ≤ p.1 y) ∧
      (∀ x₀, 0 ≤ p.2 x₀) ∧
      ∀ x : Fin w, Qtilde x yt =
        (∑ y : ProtOut v, p.1 y * sExt w v ε y x) +
          ∑ x₀ : InvOut w v, p.2 x₀ * pointMass w x₀.1 x := fun yt ↦ by
    obtain ⟨γc, uc, h1, h2, h3⟩ := exists_col_conic_decomp hv hvw hε hQt yt
    exact ⟨⟨γc, uc⟩, h1, h2, h3⟩
  let γcol : Ytilde → ProtOut v → ℝ := fun yt ↦ (hcol yt).choose.1
  let ucol : Ytilde → InvOut w v → ℝ := fun yt ↦ (hcol yt).choose.2
  have hγcol_nonneg : ∀ yt y, 0 ≤ γcol yt y := fun yt ↦ (hcol yt).choose_spec.1
  have hucol_nonneg : ∀ yt x₀, 0 ≤ ucol yt x₀ := fun yt ↦ (hcol yt).choose_spec.2.1
  have hQ_eq : ∀ (yt : Ytilde) (x : Fin w), Qtilde x yt =
      (∑ y : ProtOut v, γcol yt y * sExt w v ε y x) +
        ∑ x₀ : InvOut w v, ucol yt x₀ * pointMass w x₀.1 x :=
    fun yt ↦ (hcol yt).choose_spec.2.2
  let γ : ProtOut v → ℝ := fun y ↦ ∑ yt : Ytilde, γcol yt y
  have hmech : IsMechanism Qtilde := hQt.isMechanism
  have hγ_valid : IsExtremalULDPGamma w v ε γ := by
    refine ⟨fun y ↦ Finset.sum_nonneg fun yt _ ↦ hγcol_nonneg yt y, fun x ↦ ?_⟩
    let x' : Fin w := ⟨x.1, lt_trans x.2 hvw⟩
    have hnot : ¬ v ≤ x'.1 := Nat.not_le.mpr x.2
    have hs_eq : ∀ y : ProtOut v,
        sExt w v ε y x' = 1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0 := fun y ↦ by
      rw [sExt_of_lt ε y (x := x') x.2]
      have hx_eq : (⟨x'.1, x.2⟩ : Fin v) = x := Fin.ext rfl
      rw [hx_eq]; split_ifs <;> ring
    calc
      ∑ y : ProtOut v, γ y * (1 + (Real.exp ε - 1) * if x ∈ y.1 then 1 else 0)
        = ∑ y : ProtOut v, ∑ yt : Ytilde, γcol yt y * sExt w v ε y x' :=
            Finset.sum_congr rfl fun y _ ↦ by rw [← hs_eq y, Finset.sum_mul]
      _ = ∑ yt : Ytilde, ∑ y : ProtOut v, γcol yt y * sExt w v ε y x' := Finset.sum_comm
      _ = ∑ yt : Ytilde, Qtilde x' yt := Finset.sum_congr rfl fun yt _ ↦ by
            rw [hQ_eq yt x', sum_invOut_mul_pointMass]; simp [hnot]
      _ = 1 := hmech.sum_eq_one x'
  have hu_sum : ∀ x₀ : InvOut w v,
      ∑ yt : Ytilde, ucol yt x₀ = 1 - ∑ y' : ProtOut v, γ y' := fun x₀ ↦ by
    have hrow := hmech.sum_eq_one x₀.1
    have hsum1 : ∑ yt : Ytilde, Qtilde x₀.1 yt =
        (∑ y' : ProtOut v, γ y') + ∑ yt : Ytilde, ucol yt x₀ := by
      calc
        ∑ yt : Ytilde, Qtilde x₀.1 yt
          = ∑ yt : Ytilde, ((∑ y : ProtOut v, γcol yt y * sExt w v ε y x₀.1) + ucol yt x₀) :=
              Finset.sum_congr rfl fun yt _ ↦ by
                rw [hQ_eq yt x₀.1, sum_invOut_mul_pointMass]; simp [x₀.2]
        _ = (∑ yt : Ytilde, ∑ y : ProtOut v, γcol yt y) + ∑ yt : Ytilde, ucol yt x₀ := by
              rw [Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun yt _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
              rw [sExt_of_le ε y x₀.2, mul_one]
        _ = (∑ y : ProtOut v, γ y) + ∑ yt : Ytilde, ucol yt x₀ := by rw [Finset.sum_comm]
    linarith
  by_cases hne_Yt : Nonempty Ytilde
  swap
  · have : IsEmpty Ytilde := not_nonempty_iff.mp hne_Yt
    have h0 := hmech.sum_eq_one ⟨0, by omega⟩
    simp at h0
  obtain ⟨yt₀⟩ := hne_Yt
  let pmf₀ : Ytilde → ℝ := fun yt ↦ if yt = yt₀ then 1 else 0
  have hpmf₀_nonneg : ∀ yt, 0 ≤ pmf₀ yt := fun yt ↦ by dsimp [pmf₀]; split_ifs <;> norm_num
  have hpmf₀_sum : ∑ yt : Ytilde, pmf₀ yt = 1 := by simp [pmf₀]
  let rem : ℝ := 1 - ∑ y' : ProtOut v, γ y'
  have hrem_nonneg : 0 ≤ rem := one_sub_sum_nonneg_of_isExtremalULDPGamma hv hε.le hγ_valid
  let T : ExtremalOut w v → Ytilde → ℝ
    | Sum.inl y, yt => if γ y = 0 then pmf₀ yt else γcol yt y / γ y
    | Sum.inr x₀, yt => if rem = 0 then pmf₀ yt else ucol yt x₀ / rem
  have hT_kern : InformationTheory.IsDiscreteMarkovKernel T := by
    rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun yOut yt ↦ ?_, fun yOut ↦ ?_⟩
    · cases yOut with
      | inl y => dsimp [T]; split_ifs <;>
          [exact hpmf₀_nonneg yt; exact div_nonneg (hγcol_nonneg yt y) (hγ_valid.1 y)]
      | inr x₀ => dsimp [T]; split_ifs <;>
          [exact hpmf₀_nonneg yt; exact div_nonneg (hucol_nonneg yt x₀) hrem_nonneg]
    · cases yOut with
      | inl y =>
        dsimp [T]
        by_cases hy0 : γ y = 0
        · simp [hy0, hpmf₀_sum]
        · simp only [hy0, ↓reduceIte, ← Finset.sum_div]; exact div_self hy0
      | inr x₀ =>
        dsimp [T]
        by_cases hr0 : rem = 0
        · simp [hr0, hpmf₀_sum]
        · simp only [hr0, ↓reduceIte, ← Finset.sum_div, hu_sum x₀]; exact div_self hr0
  refine ⟨γ, hγ_valid, ?_⟩
  rw [degrades_def]
  refine ⟨T, hT_kern, fun x yt ↦ ?_⟩
  rw [Fintype.sum_sum_type, hQ_eq yt x]
  congr 1
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [extremalULDPMech_inl_eq_mul_sExt]; dsimp [T]
    by_cases hy0 : γ y = 0
    · have hycol0 : γcol yt y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun yt' _ ↦ hγcol_nonneg yt' y)).mp hy0 yt
          (Finset.mem_univ yt)
      simp only [hy0, ↓reduceIte, hycol0, zero_mul]
    · simp only [hy0, ↓reduceIte]; field_simp [hy0]
  · refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [extremalULDPMech_inr_eq_mul_pointMass]
    change ucol yt x₀ * pointMass w x₀.1 x = (rem * pointMass w x₀.1 x) * T (Sum.inr x₀) yt
    dsimp [T]
    by_cases hr0 : rem = 0
    · have hucol0 : ucol yt x₀ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun yt' _ ↦ hucol_nonneg yt' x₀)).mp
          ((hu_sum x₀).trans hr0) yt (Finset.mem_univ yt)
      simp only [hr0, ↓reduceIte, hucol0, zero_mul]
    · simp only [hr0, ↓reduceIte]; field_simp [hr0]

/-- Class degradation version of Theorem 8 (`thm:ULDPExtremal`):
$\mathcal{Q}_{w, v, \epsilon}^{\mathrm{E}} \sqsupseteq \mathcal{Q}_{w, v, \epsilon}$. -/
theorem extremalULDPSet_degrades {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    {Ytilde : Type*} [Fintype Ytilde] {Qtilde : Fin w → Ytilde → ℝ}
    (hQt : IsULDPMechanism w v ε Qtilde) :
    ∃ Q ∈ extremalULDPSet w v ε, Degrades Q Qtilde := by
  obtain ⟨γ, hγ, hdeg⟩ := exists_extremalULDP_degrades hv hvw hε hQt
  exact ⟨extremalULDPMech w v ε γ, ⟨γ, hγ, rfl⟩, hdeg⟩

end Papers.arxiv_2509_24173
