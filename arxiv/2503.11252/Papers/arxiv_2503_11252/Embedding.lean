module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas, Sadok
   Kallel, "Constrained polynomial roots and a modulated approach to Schur stability",
   arXiv:2503.11252, https://arxiv.org/abs/2503.11252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder
public import Papers.arxiv_2503_11252.Defs

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Mixed-Monotonicity Embedding Theory and Feasible Regions (`arXiv:2503.11252`)

Formalization of Section 3 (`\label{Sec-Embedding}`, lines 319–383) and Lemma 4.2
(`\label{Lem-FeasibleRegion}`, lines 574–593) of Ziyad AlSharawi, Jose S. Cánovas, and Sadok
Kallel, *"Constrained polynomial roots and a modulated approach to Schur stability"*
(`arXiv:2503.11252v1`, `RevisedV4.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_11252.LeTau.refl`, `Papers.arxiv_2503_11252.LeTau.trans`,
  `Papers.arxiv_2503_11252.LeTau.antisymm`,
  `Papers.arxiv_2503_11252.leTau_pTau_and_pTauDual_iff`,
  `Papers.arxiv_2503_11252.isLeast_and_isGreatest_box_leTau`
- `Papers.arxiv_2503_11252.pseudoFixedExampleMap`,
  `Papers.arxiv_2503_11252.pseudoFixedExampleMap_properties`
- `Papers.arxiv_2503_11252.isGlobalAttractor_of_tauMonotone_box`,
  `Papers.arxiv_2503_11252.embeddedSystem`,
  `Papers.arxiv_2503_11252.embeddedSystem_southEast_mono`
- `Papers.arxiv_2503_11252.StrictFeasiblePair`,
  `Papers.arxiv_2503_11252.exists_strictFeasiblePair_iff`,
  `Papers.arxiv_2503_11252.exists_strictFeasiblePair_box_of_sub_lt_one`

## Source correspondence

Corresponds to `RevisedV4.tex` (`arXiv:2503.11252v1`):

- Section 3 (`\label{ordering}`, `\eqref{pointer}`, `\eqref{Eq-Pseudo}`, lines 328–366):
  `LeTau` order API, planar south-east/north-east equivalences, hypercube box vertices,
  pseudo-fixed point properties, and `pseudoFixedExampleMap`.
- Section 3 (`\label{Th-GlobalStability}`, `\eqref{theoremi}`, lines 371–382):
  `isGlobalAttractor_of_tauMonotone_box`, `diffStateMap`, `embeddedSystem`, and
  `embeddedSystem_southEast_mono`.
- Section 4, Lemma 4.2 (`\label{Lem-FeasibleRegion}`, lines 574–593): `StrictFeasiblePair`,
  `exists_strictFeasiblePair_iff`, `exists_strictFeasiblePair_box_of_sub_lt_one`, and the
  three sign specializations.

## Formalization Notes

Two statement discrepancies in `RevisedV4.tex` (`arXiv:2503.11252v1`) are repaired here and
documented with counterexample witnesses in `README.md#formalization-notes`:

1. **Continuity of $F$ in `\label{Th-GlobalStability}` (lines 371–377)**: `Continuous F`
   (present in Corollary 2.12 of AlSharawi–Cánovas–Kallel 2023) is included explicitly in
   `isGlobalAttractor_of_tauMonotone_box` so monotone corner limits solve $(P_\tau, P_\tau^t)$.
2. **Strict inequalities and sign branch in `\label{Lem-FeasibleRegion}` (lines 576–591)**:
   `\eqref{theoremi}` requires strict inequalities (`StrictFeasiblePair`, master criterion
   $s - t < 1$), and item (iii) equates with $|s| + |t| < 1$ on $0 < s$, $t < 0$ (or
   $0 \le s$, $t \le 0$).
-/

public section

namespace Papers.arxiv_2503_11252

open PaperLib

/-! ### 1. Partial-Order API, Hypercube Vertices, Planar Orders, and Pseudo-Fixed Points -/

/-- Reflexivity of the $\tau$-partial order `LeTau τ`. -/
theorem LeTau.refl {k : ℕ} (τ : Fin k → ℤ) (x : Fin k → ℝ) : LeTau τ x x :=
  leTau_iff.mpr fun _ ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Transitivity of the $\tau$-partial order `LeTau τ`. -/
theorem LeTau.trans {k : ℕ} {τ : Fin k → ℤ} {x y z : Fin k → ℝ}
    (hxy : LeTau τ x y) (hyz : LeTau τ y z) : LeTau τ x z := by
  rw [leTau_iff] at hxy hyz ⊢
  exact fun i ↦ ⟨fun h1 ↦ ((hxy i).1 h1).trans ((hyz i).1 h1),
    fun h2 ↦ ((hyz i).2 h2).trans ((hxy i).2 h2)⟩

/-- Antisymmetry of `LeTau τ` when $\tau$ is a sign signature taking values in $\{-1, 1\}$. -/
theorem LeTau.antisymm {k : ℕ} {τ : Fin k → ℤ} (hτ : IsSignSignature τ) {x y : Fin k → ℝ}
    (hxy : LeTau τ x y) (hyx : LeTau τ y x) : x = y := by
  rw [leTau_iff] at hxy hyx; ext i
  rcases isSignSignature_iff.mp hτ i with h1 | h2
  · exact le_antisymm ((hxy i).1 h1) ((hyx i).1 h1)
  · exact le_antisymm ((hyx i).2 h2) ((hxy i).2 h2)

/-- Under `IsSignSignature τ`, `LeTau τ` coincides with `Dynamics.OrthantLE` for the Boolean
orientation `fun i ↦ decide (τ i = 1)`. -/
theorem leTau_iff_orthantLE {k : ℕ} {τ : Fin k → ℤ} (hτ : IsSignSignature τ)
    {u v : Fin k → ℝ} :
    LeTau τ u v ↔ Dynamics.OrthantLE (fun i ↦ decide (τ i = 1)) u v := by
  rw [leTau_iff, Dynamics.orthantLE_iff_ite]; refine forall_congr' fun i ↦ ?_
  rcases isSignSignature_iff.mp hτ i with h1 | h2 <;> [simp [h1]; simp [h2]]

/-- For $\tau = (1, -1)$, `LeTau ![1, -1]` corresponds via `Dynamics.planarVecEquiv` to the
planar south-east ordering `Dynamics.SouthEastLE` on `ℝ × ℝ`. -/
theorem leTau_one_neg_one_iff_southEastLE {u v : Fin 2 → ℝ} :
    LeTau ![1, -1] u v ↔
      Dynamics.SouthEastLE (Dynamics.planarVecEquiv u) (Dynamics.planarVecEquiv v) := by
  rw [leTau_iff, Fin.forall_fin_two]; simp

/-- For $\tau = (1, 1)$, `LeTau ![1, 1]` corresponds via `Dynamics.planarVecEquiv` to the
planar north-east ordering `Dynamics.NorthEastLE` on `ℝ × ℝ`. -/
theorem leTau_one_one_iff_northEastLE {u v : Fin 2 → ℝ} :
    LeTau ![1, 1] u v ↔
      Dynamics.NorthEastLE (Dynamics.planarVecEquiv u) (Dynamics.planarVecEquiv v) := by
  rw [leTau_iff, Fin.forall_fin_two]; simp

/-- Diagonal values of `pTau` collapse to the constant vector `fun _ ↦ c`. -/
@[simp] theorem pTau_same {k : ℕ} (τ : Fin k → ℤ) (c : ℝ) : pTau τ c c = fun _ ↦ c := by
  ext i; simp

/-- Diagonal values of `pTauDual` collapse to the constant vector `fun _ ↦ c`. -/
@[simp] theorem pTauDual_same {k : ℕ} (τ : Fin k → ℤ) (c : ℝ) : pTauDual τ c c = fun _ ↦ c := by
  ext i; simp

private lemma leTau_pTau_pTauDual_of_le {k : ℕ} {τ : Fin k → ℤ} {x y : ℝ} (hxy : x ≤ y) :
    LeTau τ (pTau τ x y) (pTauDual τ x y) := by
  rw [leTau_iff]; refine fun i ↦ ⟨fun h1 ↦ by simp [h1, hxy], fun _ ↦ ?_⟩
  have hne : τ i ≠ 1 := by omega
  simp [hne, hxy]

private lemma leTau_pTau_of_le_of_ge {k : ℕ} {τ : Fin k → ℤ} {x₁ y₁ x₂ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) : LeTau τ (pTau τ x₁ y₁) (pTau τ x₂ y₂) := by
  rw [leTau_iff]; refine fun i ↦ ⟨fun h1 ↦ by simp [h1, hx], fun _ ↦ ?_⟩
  have hne : τ i ≠ 1 := by omega
  simp [hne, hy]

private lemma leTau_pTauDual_of_le_of_ge {k : ℕ} {τ : Fin k → ℤ} {x₁ y₁ x₂ y₂ : ℝ}
    (hx : x₂ ≤ x₁) (hy : y₁ ≤ y₂) : LeTau τ (pTauDual τ x₁ y₁) (pTauDual τ x₂ y₂) := by
  rw [pTauDual_def, pTauDual_def]; exact leTau_pTau_of_le_of_ge hy hx

/-- Under `IsSignSignature τ`, the $\le_\tau$-order interval between `pTau τ x y` and
`pTauDual τ x y` coincides with the coordinatewise hypercube $[x, y]^k$. -/
theorem leTau_pTau_and_pTauDual_iff {k : ℕ} {τ : Fin k → ℤ} (hτ : IsSignSignature τ)
    {x y : ℝ} {u : Fin k → ℝ} :
    (LeTau τ (pTau τ x y) u ∧ LeTau τ u (pTauDual τ x y)) ↔
      ∀ i : Fin k, x ≤ u i ∧ u i ≤ y := by
  rw [leTau_iff, leTau_iff, ← forall_and]; refine forall_congr' fun i ↦ ?_
  rcases isSignSignature_iff.mp hτ i with h1 | h2 <;> [simp [h1]; simp [h2, and_comm]]

/-- For `a ≤ b` and `IsSignSignature τ`, `boxMinTau τ a b` and `boxMaxTau τ a b` belong to the
hypercube `{u : Fin k → ℝ | ∀ i, a ≤ u i ∧ u i ≤ b}` and form its $\le_\tau$-least and
$\le_\tau$-greatest elements. -/
theorem isLeast_and_isGreatest_box_leTau {k : ℕ} {τ : Fin k → ℤ} (hτ : IsSignSignature τ)
    {a b : ℝ} (hab : a ≤ b) :
    (boxMinTau τ a b ∈ {u : Fin k → ℝ | ∀ i, a ≤ u i ∧ u i ≤ b} ∧
        ∀ u ∈ {v : Fin k → ℝ | ∀ i, a ≤ v i ∧ v i ≤ b}, LeTau τ (boxMinTau τ a b) u) ∧
      (boxMaxTau τ a b ∈ {u : Fin k → ℝ | ∀ i, a ≤ u i ∧ u i ≤ b} ∧
        ∀ u ∈ {v : Fin k → ℝ | ∀ i, a ≤ v i ∧ v i ≤ b}, LeTau τ u (boxMaxTau τ a b)) := by
  rw [boxMinTau_def, boxMaxTau_def]
  have hmin : pTau τ a b ∈ {u : Fin k → ℝ | ∀ i, a ≤ u i ∧ u i ≤ b} :=
    (leTau_pTau_and_pTauDual_iff hτ).mp ⟨LeTau.refl τ _, leTau_pTau_pTauDual_of_le hab⟩
  have hmax : pTauDual τ a b ∈ {u : Fin k → ℝ | ∀ i, a ≤ u i ∧ u i ≤ b} :=
    (leTau_pTau_and_pTauDual_iff hτ).mp ⟨leTau_pTau_pTauDual_of_le hab, LeTau.refl τ _⟩
  exact ⟨⟨hmin, fun u hu ↦ ((leTau_pTau_and_pTauDual_iff hτ).mpr hu).1⟩,
    ⟨hmax, fun u hu ↦ ((leTau_pTau_and_pTauDual_iff hτ).mpr hu).2⟩⟩

/-- Symmetry of pseudo-fixed points: `(x, y)` is a pseudo-fixed point of `F` with respect to `τ`
if and only if `(y, x)` is a pseudo-fixed point of `F` with respect to `τ`. -/
theorem isPseudoFixedPt_comm {k : ℕ} {τ : Fin k → ℤ} {F : (Fin k → ℝ) → ℝ} {x y : ℝ} :
    IsPseudoFixedPt τ F x y ↔ IsPseudoFixedPt τ F y x := by
  simp only [isPseudoFixedPt_iff, pTauDual_def]
  exact ⟨fun ⟨hne, hx, hy⟩ ↦ ⟨hne.symm, hy, hx⟩, fun ⟨hne, hy, hx⟩ ↦ ⟨hne.symm, hx, hy⟩⟩

/-- If `(x, y)` is the unique solution to `F (pTau τ x y) = x ∧ F (pTauDual τ x y) = y`, then
`x = y` and `x` is a scalar fixed point of `F`. -/
theorem eq_and_isScalarFixedPt_of_unique_pTau_system {k : ℕ} {τ : Fin k → ℤ}
    {F : (Fin k → ℝ) → ℝ} {x y : ℝ}
    (hsol : F (pTau τ x y) = x ∧ F (pTauDual τ x y) = y)
    (huniq : ∀ x' y' : ℝ,
      F (pTau τ x' y') = x' ∧ F (pTauDual τ x' y') = y' → x' = x ∧ y' = y) :
    x = y ∧ IsScalarFixedPt F x := by
  have hswap : F (pTau τ y x) = y ∧ F (pTauDual τ y x) = x :=
    ⟨pTauDual_def τ x y ▸ hsol.2, (pTauDual_def τ y x).symm ▸ hsol.1⟩
  have hxy : x = y := (huniq y x hswap).1.symm
  refine ⟨hxy, isScalarFixedPt_iff.mpr ?_⟩
  have hx := hsol.1; rw [← hxy, pTau_same] at hx; exact hx

/-! ### 2. Planar Pseudo-Fixed Point Illustration -/

/-- The planar linear map $F_1(u_0, u_1) = s u_0 + (s - 1) u_1$ illustrating coexistence of a
unique scalar fixed point with a line of pseudo-fixed points. -/
def pseudoFixedExampleMap (s : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  s * u 0 + (s - 1) * u 1

theorem pseudoFixedExampleMap_def (s : ℝ) :
    pseudoFixedExampleMap s = fun u : Fin 2 → ℝ ↦ s * u 0 + (s - 1) * u 1 := by rfl

@[simp, grind =] theorem pseudoFixedExampleMap_apply (s : ℝ) (u : Fin 2 → ℝ) :
    pseudoFixedExampleMap s u = s * u 0 + (s - 1) * u 1 := by rfl

/-- For `0 < s` and `s < 1`, `pseudoFixedExampleMap s` is $\le_{(1, -1)}$-monotone. -/
theorem isTauMonotone_pseudoFixedExampleMap {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IsTauMonotone ![1, -1] (pseudoFixedExampleMap s) := by
  rw [isTauMonotone_iff]
  intro u v huv
  rw [leTau_iff, Fin.forall_fin_two] at huv
  have hterm0 := mul_le_mul_of_nonneg_left (huv.1.1 (by simp)) hs₀.le
  have hterm1 := mul_le_mul_of_nonpos_left (huv.2.2 (by simp)) (sub_nonpos.mpr hs₁.le)
  simpa only [pseudoFixedExampleMap_apply] using add_le_add hterm0 hterm1

/-- For `s < 1`, `0` is the unique scalar fixed point of `pseudoFixedExampleMap s`. -/
theorem isScalarFixedPt_pseudoFixedExampleMap_iff {s : ℝ} (hs₁ : s < 1) {c : ℝ} :
    IsScalarFixedPt (pseudoFixedExampleMap s) c ↔ c = 0 := by
  rw [isScalarFixedPt_iff, pseudoFixedExampleMap_apply]
  exact ⟨fun hc ↦ by nlinarith, by rintro rfl; ring⟩

/-- For `s < 1`, the pseudo-fixed points of `pseudoFixedExampleMap s` with respect to `![1, -1]`
are precisely the pairs `(x, y)` with `x ≠ 0` and `y = -x`. -/
theorem isPseudoFixedPt_pseudoFixedExampleMap_iff {s : ℝ} (hs₁ : s < 1) {x y : ℝ} :
    IsPseudoFixedPt ![1, -1] (pseudoFixedExampleMap s) x y ↔ x ≠ 0 ∧ y = -x := by
  rw [isPseudoFixedPt_iff]
  simp only [pseudoFixedExampleMap_apply, pTau_apply, pTauDual_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]
  refine ⟨fun ⟨hne, hx, _⟩ ↦ ⟨?_, by nlinarith⟩, ?_⟩
  · rintro rfl; exact hne (by nlinarith)
  · rintro ⟨hx0, rfl⟩; exact ⟨fun h ↦ hx0 (by linarith), by ring, by ring⟩

/-- Combined properties of `pseudoFixedExampleMap s` for `0 < s < 1`: $\le_{(1, -1)}$
monotonicity, unique scalar fixed point `0`, and pseudo-fixed point locus `{(x, -x) | x ≠ 0}`.
-/
theorem pseudoFixedExampleMap_properties {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IsTauMonotone ![1, -1] (pseudoFixedExampleMap s) ∧
      (∀ c : ℝ, IsScalarFixedPt (pseudoFixedExampleMap s) c ↔ c = 0) ∧
      (∀ x y : ℝ,
        IsPseudoFixedPt ![1, -1] (pseudoFixedExampleMap s) x y ↔ x ≠ 0 ∧ y = -x) :=
  ⟨isTauMonotone_pseudoFixedExampleMap hs₀ hs₁,
    fun _ ↦ isScalarFixedPt_pseudoFixedExampleMap_iff hs₁,
    fun _ _ ↦ isPseudoFixedPt_pseudoFixedExampleMap_iff hs₁⟩

/-! ### 3. Global Attractivity via Box Squeezing and the Embedded System -/

private lemma continuous_pTau_uncurry {k : ℕ} (τ : Fin k → ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ pTau τ p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_; simp only [pTau_apply]
  split_ifs
  · exact continuous_fst
  · exact continuous_snd

private lemma continuous_pTauDual_uncurry {k : ℕ} (τ : Fin k → ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ pTauDual τ p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_; simp only [pTauDual_apply]
  split_ifs
  · exact continuous_snd
  · exact continuous_fst

/-- Global attractivity for $\tau$-monotone $k$-th order difference equations: if $k \ge 1$,
$\tau$ is a sign signature, $F : (\mathrm{Fin}\,k \to \mathbb{R}) \to \mathbb{R}$ is continuous
and $\tau$-monotone, $\bar{x}$ is the unique scalar fixed point of $F$, $F$ has no
$\tau$-pseudo-fixed points, and every initial state $X_0 \in \mathbb{R}^k$ can be enclosed in a
$\tau$-box $[P_\tau(x, y), P_\tau^t(x, y)]_\tau$ with $x \le y$, $x < F(P_\tau(x, y))$, and
$F(P_\tau^t(x, y)) < y$, then $\bar{x}$ is a global attractor of $F$. -/
theorem isGlobalAttractor_of_tauMonotone_box {k : ℕ} (hk : 1 ≤ k) {τ : Fin k → ℤ}
    (hτ : IsSignSignature τ) {F : (Fin k → ℝ) → ℝ} (hcont : Continuous F)
    (hmono : IsTauMonotone τ F) {xbar : ℝ} (hfix : IsScalarFixedPt F xbar)
    (huniq : ∀ c : ℝ, IsScalarFixedPt F c → c = xbar)
    (hnopseudo : ∀ x y : ℝ, ¬ IsPseudoFixedPt τ F x y)
    (hbox : ∀ X₀ : Fin k → ℝ, ∃ x y : ℝ, x ≤ y ∧
      LeTau τ (pTau τ x y) X₀ ∧ LeTau τ X₀ (pTauDual τ x y) ∧
      x < F (pTau τ x y) ∧ F (pTauDual τ x y) < y) :
    IsGlobalAttractor F xbar := by
  rw [isGlobalAttractor_iff]
  refine ⟨hfix, fun x hx ↦ ?_⟩
  let X₀ : Fin k → ℝ := fun i ↦ x i.rev.1
  obtain ⟨a₀, b₀, hab₀, hlo₀, hhi₀, ha_lt, hb_lt⟩ := hbox X₀
  have hinit_box : ∀ j < k, a₀ ≤ x j ∧ x j ≤ b₀ := by
    have hX₀ := (leTau_pTau_and_pTauDual_iff hτ).mp ⟨hlo₀, hhi₀⟩
    intro j hj
    have hval : (Fin.mk j hj).rev.rev.1 = j := congrArg Fin.val (Fin.rev_rev ⟨j, hj⟩)
    simpa only [X₀, hval] using hX₀ (Fin.mk j hj).rev
  let ab : ℕ → ℝ × ℝ := fun m ↦
    Nat.rec (a₀, b₀) (fun _ p ↦ (F (pTau τ p.1 p.2), F (pTauDual τ p.1 p.2))) m
  let a : ℕ → ℝ := fun m ↦ (ab m).1
  let b : ℕ → ℝ := fun m ↦ (ab m).2
  have ha_succ : ∀ m : ℕ, a (m + 1) = F (pTau τ (a m) (b m)) := fun _ ↦ rfl
  have hb_succ : ∀ m : ℕ, b (m + 1) = F (pTauDual τ (a m) (b m)) := fun _ ↦ rfl
  have hstep : ∀ m : ℕ, a m ≤ a (m + 1) ∧ a (m + 1) ≤ b (m + 1) ∧ b (m + 1) ≤ b m := fun m ↦ by
    induction m with
    | zero =>
      exact ⟨ha_lt.le, isTauMonotone_iff.mp hmono (leTau_pTau_pTauDual_of_le hab₀), hb_lt.le⟩
    | succ m ih =>
      rw [ha_succ (m + 1), hb_succ (m + 1), ha_succ m, hb_succ m]
      exact ⟨isTauMonotone_iff.mp hmono (leTau_pTau_of_le_of_ge ih.1 ih.2.2),
        isTauMonotone_iff.mp hmono (leTau_pTau_pTauDual_of_le ih.2.1),
        isTauMonotone_iff.mp hmono (leTau_pTauDual_of_le_of_ge ih.1 ih.2.2)⟩
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun m ↦ (hstep m).1
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun m ↦ (hstep m).2.2
  have hab : ∀ m : ℕ, a m ≤ b m :=
    fun m ↦ (hstep m).1.trans ((hstep m).2.1.trans (hstep m).2.2)
  have hsq0 : ∀ n : ℕ, a 0 ≤ x n ∧ x n ≤ b 0 := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      by_cases hnk : n < k
      · exact hinit_box n hnk
      · have hle : k ≤ n := Nat.le_of_not_lt hnk
        have hxn : x n = F (fun i : Fin k ↦ x ((n - k) + i.rev.1)) := by
          simpa [Nat.sub_add_cancel hle] using isDiffEqSolution_iff.mp hx (n - k)
        have hu_tau := (leTau_pTau_and_pTauDual_iff hτ).mpr
          fun i : Fin k ↦ ihn ((n - k) + i.rev.1) (by omega)
        rw [hxn]
        exact ⟨(hstep 0).1.trans (isTauMonotone_iff.mp hmono hu_tau.1),
          (isTauMonotone_iff.mp hmono hu_tau.2).trans (hstep 0).2.2⟩
  have hsq : ∀ m : ℕ, ∀ n ≥ m * k, a m ≤ x n ∧ x n ≤ b m := fun m ↦ by
    induction m with
    | zero => exact fun n _ ↦ hsq0 n
    | succ m ih =>
      intro n hn
      have hmk : (m + 1) * k = m * k + k := Nat.succ_mul m k
      have hle : k ≤ n := by omega
      have hxn : x n = F (fun i : Fin k ↦ x ((n - k) + i.rev.1)) := by
        simpa [Nat.sub_add_cancel hle] using isDiffEqSolution_iff.mp hx (n - k)
      have hu_tau := (leTau_pTau_and_pTauDual_iff hτ).mpr
        fun i : Fin k ↦ ih ((n - k) + i.rev.1) (by omega)
      rw [hxn, ha_succ m, hb_succ m]
      exact ⟨isTauMonotone_iff.mp hmono hu_tau.1, isTauMonotone_iff.mp hmono hu_tau.2⟩
  have ha_bdd : BddAbove (Set.range a) :=
    ⟨b 0, by rintro _ ⟨m, rfl⟩; exact (hab m).trans (hb_anti (Nat.zero_le m))⟩
  have hb_bdd : BddBelow (Set.range b) :=
    ⟨a 0, by rintro _ ⟨m, rfl⟩; exact (ha_mono (Nat.zero_le m)).trans (hab m)⟩
  let astar : ℝ := ⨆ m, a m
  let bstar : ℝ := ⨅ m, b m
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds astar) := tendsto_atTop_ciSup ha_mono ha_bdd
  have hb_lim : Filter.Tendsto b Filter.atTop (nhds bstar) := tendsto_atTop_ciInf hb_anti hb_bdd
  have hab_lim : Filter.Tendsto (fun m ↦ (a m, b m)) Filter.atTop (nhds (astar, bstar)) :=
    ha_lim.prodMk_nhds hb_lim
  have hFa : F (pTau τ astar bstar) = astar :=
    tendsto_nhds_unique
      ((hcont.comp (continuous_pTau_uncurry τ)).tendsto (astar, bstar) |>.comp hab_lim)
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr ha_lim)
  have hFb : F (pTauDual τ astar bstar) = bstar :=
    tendsto_nhds_unique
      ((hcont.comp (continuous_pTauDual_uncurry τ)).tendsto (astar, bstar) |>.comp hab_lim)
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr hb_lim)
  have hab_eq : astar = bstar := by
    by_contra hne
    exact hnopseudo astar bstar (isPseudoFixedPt_iff.mpr ⟨hne, hFa, hFb⟩)
  have hastar_fix : IsScalarFixedPt F astar := by
    rw [isScalarFixedPt_iff]
    have hFa' := hFa; rw [← hab_eq, pTau_same] at hFa'; exact hFa'
  have hastar_eq : astar = xbar := huniq astar hastar_fix
  have hbstar_eq : bstar = xbar := hab_eq.symm.trans hastar_eq
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ n / k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M * k, fun n hn ↦ (Nat.le_div_iff_mul_le hk).mpr hn⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hastar_eq ▸ ha_lim.comp hdiv) (hbstar_eq ▸ hb_lim.comp hdiv)
    (fun n ↦ (hsq (n / k) n (Nat.div_mul_le_self n k)).1)
    (fun n ↦ (hsq (n / k) n (Nat.div_mul_le_self n k)).2)

/-- The state-space delay shift map $S_F : \mathbb{R}^k \to \mathbb{R}^k$ sending
$(u_0, u_1, \dots, u_{k-1})$ to $(F(u), u_0, \dots, u_{k-2})$. -/
def diffStateMap {k : ℕ} (F : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun j ↦ if j.1 = 0 then F u else u ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩

theorem diffStateMap_def {k : ℕ} (F : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) :
    diffStateMap F u = fun j ↦
      if j.1 = 0 then F u
      else u ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ := by rfl

@[simp, grind =] theorem diffStateMap_apply {k : ℕ} (F : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ)
    (j : Fin k) :
    diffStateMap F u j =
      if j.1 = 0 then F u
      else u ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ := by rfl

private def embeddedFirst {k : ℕ} (τ : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ)
    (u v : Fin k → ℝ) : Fin k → ℝ :=
  fun j ↦
    if j.1 = 0 then (if τ j = 1 then F u else F v)
    else
      let j' : Fin k := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩
      if τ j = τ j' then u j' else v j'

/-- The coupled embedded system $G_{\tau, F}$ on
$(\mathrm{Fin}\,k \to \mathbb{R}) \times (\mathrm{Fin}\,k \to \mathbb{R})$ extending
`diffStateMap F` from the diagonal so as to be monotone under
$(u_1, v_1) \le_{se} (u_2, v_2) \iff u_1 \le_\tau u_2 \land v_2 \le_\tau v_1$. -/
def embeddedSystem {k : ℕ} (τ : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (embeddedFirst τ F p.1 p.2, embeddedFirst τ F p.2 p.1)

theorem embeddedSystem_def {k : ℕ} (τ : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    embeddedSystem τ F p =
      (fun j ↦ if j.1 = 0 then (if τ j = 1 then F p.1 else F p.2)
          else
            let j' : Fin k := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩
            if τ j = τ j' then p.1 j' else p.2 j',
        fun j ↦ if j.1 = 0 then (if τ j = 1 then F p.2 else F p.1)
          else
            let j' : Fin k := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩
            if τ j = τ j' then p.2 j' else p.1 j') := by rfl

/-- On the diagonal `(u, u)`, `embeddedSystem τ F` restricts to
`(diffStateMap F u, diffStateMap F u)`. -/
@[simp] theorem embeddedSystem_diag {k : ℕ} (τ : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ)
    (u : Fin k → ℝ) :
    embeddedSystem τ F (u, u) = (diffStateMap F u, diffStateMap F u) := by
  ext j <;> simp [embeddedSystem, embeddedFirst]

private lemma leTau_embeddedFirst_of_leTau {k : ℕ} {τ : Fin k → ℤ} (hτ : IsSignSignature τ)
    {F : (Fin k → ℝ) → ℝ} (hmono : IsTauMonotone τ F) {u₁ v₁ u₂ v₂ : Fin k → ℝ}
    (hu : LeTau τ u₁ u₂) (hv : LeTau τ v₂ v₁) :
    LeTau τ (embeddedFirst τ F u₁ v₁) (embeddedFirst τ F u₂ v₂) := by
  rw [leTau_iff]
  intro j
  by_cases hj : j.1 = 0
  · refine ⟨fun h1 ↦ by simp [embeddedFirst, hj, h1, isTauMonotone_iff.mp hmono hu], fun _ ↦ ?_⟩
    have hne : τ j ≠ 1 := by omega
    simp [embeddedFirst, hj, hne, isTauMonotone_iff.mp hmono hv]
  · let j' : Fin k := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩
    have hu' := leTau_iff.mp hu j'
    have hv' := leTau_iff.mp hv j'
    rcases isSignSignature_iff.mp hτ j' with hj'1 | hj'2
    · refine ⟨fun h1 ↦ by simp [embeddedFirst, hj, h1, j', hj'1, hu'.1 hj'1], fun h2 ↦ ?_⟩
      simp [embeddedFirst, hj, h2, j', hj'1, show (-1 : ℤ) ≠ 1 by decide, hv'.1 hj'1]
    · refine ⟨fun h1 ↦ ?_, fun h2 ↦ by simp [embeddedFirst, hj, h2, j', hj'2, hu'.2 hj'2]⟩
      simp [embeddedFirst, hj, h1, j', hj'2, show (1 : ℤ) ≠ -1 by decide, hv'.2 hj'2]

/-- Southeast monotonicity of `embeddedSystem τ F`: whenever `τ` is a sign signature and `F` is
$\tau$-monotone, `u₁ ≤_τ u₂` and `v₂ ≤_τ v₁` imply
`(embeddedSystem τ F (u₁, v₁)).1 ≤_τ (embeddedSystem τ F (u₂, v₂)).1` and
`(embeddedSystem τ F (u₂, v₂)).2 ≤_τ (embeddedSystem τ F (u₁, v₁)).2`. -/
theorem embeddedSystem_southEast_mono {k : ℕ} {τ : Fin k → ℤ} (hτ : IsSignSignature τ)
    {F : (Fin k → ℝ) → ℝ} (hmono : IsTauMonotone τ F) {u₁ v₁ u₂ v₂ : Fin k → ℝ}
    (hse : LeTau τ u₁ u₂ ∧ LeTau τ v₂ v₁) :
    LeTau τ (embeddedSystem τ F (u₁, v₁)).1 (embeddedSystem τ F (u₂, v₂)).1 ∧
      LeTau τ (embeddedSystem τ F (u₂, v₂)).2 (embeddedSystem τ F (u₁, v₁)).2 :=
  ⟨leTau_embeddedFirst_of_leTau hτ hmono hse.1 hse.2,
    leTau_embeddedFirst_of_leTau hτ hmono hse.2 hse.1⟩

/-- Every linear difference map `linearDiffMap a` is continuous on `Fin n → ℝ`. -/
theorem continuous_linearDiffMap {n : ℕ} (a : Fin n → ℝ) : Continuous (linearDiffMap a) := by
  rw [linearDiffMap_def]; fun_prop

/-- The origin `0` is always a scalar fixed point of `linearDiffMap a`. -/
theorem isScalarFixedPt_linearDiffMap_zero {n : ℕ} (a : Fin n → ℝ) :
    IsScalarFixedPt (linearDiffMap a) 0 := by simp

/-! ### 4. Strict Linear Feasible Pairs -/

/-- A pair $(x, y) \in \mathbb{R}^2$ is strictly feasible for the linear squeezing parameters
$(s, t) \in \mathbb{R}^2$ if $x \le y$, $x < s x + t y$, and $t x + s y < y$. -/
def StrictFeasiblePair (s t x y : ℝ) : Prop :=
  x ≤ y ∧ x < s * x + t * y ∧ t * x + s * y < y

theorem strictFeasiblePair_def (s t x y : ℝ) :
    StrictFeasiblePair s t x y = (x ≤ y ∧ x < s * x + t * y ∧ t * x + s * y < y) := by rfl

@[simp, grind =] theorem strictFeasiblePair_iff {s t x y : ℝ} :
    StrictFeasiblePair s t x y ↔ x ≤ y ∧ x < s * x + t * y ∧ t * x + s * y < y := by rfl

/-- Every strict feasible pair `(x, y)` satisfies the strict inequality `x < y`. -/
theorem StrictFeasiblePair.lt {s t x y : ℝ} (h : StrictFeasiblePair s t x y) : x < y := by
  rcases strictFeasiblePair_iff.mp h with ⟨hxy, h1, h2⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · linarith
  · exact hlt

/-- Master existence criterion for strict linear feasible pairs: `(s, t)` admits some `(x, y)`
satisfying `StrictFeasiblePair s t x y` if and only if `s - t < 1`. -/
theorem exists_strictFeasiblePair_iff (s t : ℝ) :
    (∃ x y : ℝ, StrictFeasiblePair s t x y) ↔ s - t < 1 := by
  constructor
  · rintro ⟨x, y, h⟩
    have hlt : x < y := h.lt
    rcases strictFeasiblePair_iff.mp h with ⟨_, h1, h2⟩
    have hpos : 0 < 1 - s + t :=
      pos_of_mul_pos_left (by linarith : 0 < (1 - s + t) * (y - x)) (sub_nonneg.mpr hlt.le)
    linarith
  · exact fun hst ↦ ⟨-1, 1, strictFeasiblePair_iff.mpr ⟨by norm_num, by linarith, by linarith⟩⟩

/-- Whenever `s - t < 1` and `IsSignSignature τ`, every initial vector `X₀ : Fin k → ℝ` can be
enclosed in a symmetric box `[pTau τ (-M) M, pTauDual τ (-M) M]_τ` whose endpoints form a
`StrictFeasiblePair s t`. -/
theorem exists_strictFeasiblePair_box_of_sub_lt_one {k : ℕ} {τ : Fin k → ℤ}
    (hτ : IsSignSignature τ) {s t : ℝ} (hst : s - t < 1) (X₀ : Fin k → ℝ) :
    ∃ x y : ℝ, StrictFeasiblePair s t x y ∧
      LeTau τ (pTau τ x y) X₀ ∧ LeTau τ X₀ (pTauDual τ x y) := by
  let M : ℝ := 1 + ∑ i : Fin k, |X₀ i|
  have hsum_nonneg : 0 ≤ ∑ i : Fin k, |X₀ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (X₀ i)
  have hM_pos : 0 < M := by linarith
  have hgap : 0 < (1 - s + t) * M := mul_pos (by linarith) hM_pos
  refine ⟨-M, M, strictFeasiblePair_iff.mpr ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  refine (leTau_pTau_and_pTauDual_iff hτ).mpr fun i ↦ ?_
  have hi : |X₀ i| ≤ ∑ j : Fin k, |X₀ j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (X₀ j)) (Finset.mem_univ i)
  exact abs_le.mp (by linarith : |X₀ i| ≤ M)

/-- For `s = 0`, a strict feasible pair exists if and only if `-1 < t`. -/
theorem exists_strictFeasiblePair_zero_left_iff (t : ℝ) :
    (∃ x y : ℝ, StrictFeasiblePair 0 t x y) ↔ -1 < t := by
  rw [exists_strictFeasiblePair_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `t = 0`, a strict feasible pair exists if and only if `s < 1`. -/
theorem exists_strictFeasiblePair_zero_right_iff (s : ℝ) :
    (∃ x y : ℝ, StrictFeasiblePair s 0 x y) ↔ s < 1 := by
  rw [exists_strictFeasiblePair_iff, sub_zero]

/-- For `0 ≤ s` and `t ≤ 0`, a strict feasible pair exists if and only if `|s| + |t| < 1`. -/
theorem exists_strictFeasiblePair_nonneg_nonpos_iff {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 0) :
    (∃ x y : ℝ, StrictFeasiblePair s t x y) ↔ |s| + |t| < 1 := by
  rw [exists_strictFeasiblePair_iff, abs_of_nonneg hs, abs_of_nonpos ht, sub_eq_add_neg]

/-- For `0 < s` and `t < 0`, a strict feasible pair exists if and only if `|s| + |t| < 1`. -/
theorem exists_strictFeasiblePair_pos_neg_iff {s t : ℝ} (hs : 0 < s) (ht : t < 0) :
    (∃ x y : ℝ, StrictFeasiblePair s t x y) ↔ |s| + |t| < 1 :=
  exists_strictFeasiblePair_nonneg_nonpos_iff hs.le ht.le

end Papers.arxiv_2503_11252
