module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Logunov and Dmitrii Zakharov,
   "A fractal-like configuration of point-line pairs for the minimal distance problem",
   arXiv:2511.10509 (v1, main.tex), https://arxiv.org/abs/2511.10509. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2511_10509.ConfigurationSpace

/-!
# Self-Affine Amplification and Recursive Extremal Bound (`arXiv:2511.10509v1`)

This module formalizes, under standard Lean axioms, the self-affine configuration union
$\tilde{X} = \bigcup_{i, j} \psi^{(w)}_{p_{i, j}, \theta_i}(X)$ and the recursive extremal bound for
$n(\delta)$ from *A fractal-like configuration of point-line pairs for the minimal distance problem*
by Alexander Logunov and Dmitrii Zakharov (`arXiv:2511.10509v1`), together with a counterexample
showing that the recursive inequality requires an upper scale condition such as $C_2 w < 1$.

## Main declarations

- **Vertically shifted centers and integer shift grid**:
  - `Papers.arxiv_2511_10509.shiftedConfig`, `Papers.arxiv_2511_10509.shiftedConfig_def`:
    vertically shifted center $((x, y + C j w^2), \theta)$ at shift index $j \in \mathbb{Z}$ and
    scale $w$.
  - `Papers.arxiv_2511_10509.shiftIndices`, `Papers.arxiv_2511_10509.card_shiftIndices_ge`:
    symmetric integer index set $\{j \in \mathbb{Z} : |j| \le \lfloor w^{-1} \rfloor\}$ of
    cardinality at least $w^{-1}$.
- **Self-affine configuration union**:
  - `Papers.arxiv_2511_10509.amplifiedConfig`,
    `Papers.arxiv_2511_10509.amplifiedConfig_subset_configSpace`,
    `Papers.arxiv_2511_10509.vertDist_shearRescale_shiftedConfig_ge_sq`,
    `Papers.arxiv_2511_10509.isVertSeparated_amplifiedConfig`,
    `Papers.arxiv_2511_10509.card_amplifiedConfig`: the two-parameter union of shear-rescaled
    copies of $X$, containment in $\Omega$, three-case pairwise vertical separation, and
    disjoint-union product cardinality.
- **Recursive extremal inequality and sharpness of the scale guard**:
  - `Papers.arxiv_2511_10509.exists_const_maxConfigCard_rescale`: existence of $C_2 \ge 1$ such
    that $n(\delta) \ge w^{-1} n(C_2 w) n(\delta / w^2)$ for all $w, \delta \in (0, 1)$ with
    $C_2 w < 1$ and $\delta \le w^2$.
  - `Papers.arxiv_2511_10509.not_exists_const_maxConfigCard_rescale_unrestricted`: refutation of
    the unrestricted statement omitting the scale bound $C_2 w < 1$.

## Source correspondence

- Section 2 (`arXiv:2511.10509v1`, `\label{lem2}` and its self-affine union proof):
  `Papers.arxiv_2511_10509.shiftedConfig`, `Papers.arxiv_2511_10509.shiftIndices`,
  `Papers.arxiv_2511_10509.card_shiftIndices_ge`, `Papers.arxiv_2511_10509.amplifiedConfig`,
  `Papers.arxiv_2511_10509.amplifiedConfig_subset_configSpace`,
  `Papers.arxiv_2511_10509.vertDist_shearRescale_shiftedConfig_ge_sq`,
  `Papers.arxiv_2511_10509.isVertSeparated_amplifiedConfig`,
  `Papers.arxiv_2511_10509.card_amplifiedConfig`,
  `Papers.arxiv_2511_10509.exists_const_maxConfigCard_rescale`,
  `Papers.arxiv_2511_10509.not_exists_const_maxConfigCard_rescale_unrestricted`.

## Formalization Notes

In `arXiv:2511.10509v1`, the statement of `\label{lem2}` quantifies over all $w, \delta \in (0, 1)$
with $\delta \le w^2$ without bounding $C_2 w$, whereas its proof explicitly assumes
$w \in (0, 1 / (4 C^2))$ with $C_2 = 4 C^2$ (and `\label{thm}` invokes `\label{lem2}` only when
$\log(1 / (C_2 w)) \ge e c_1^{-1} C_2 > 0$, which forces $C_2 w < 1$). Without a smallness
hypothesis such as $C_2 w < 1$, the inequality $n(\delta) \ge w^{-1} n(C_2 w) n(\delta / w^2)$
fails as $w \to 1^-$ for every $C_2 \ge 1$
(`Papers.arxiv_2511_10509.not_exists_const_maxConfigCard_rescale_unrestricted`); including
$C_2 w < 1$ yields `Papers.arxiv_2511_10509.exists_const_maxConfigCard_rescale`.
-/

public section

namespace Papers.arxiv_2511_10509

open EuclideanGeometry

/-! ### Vertically shifted centers and integer shift indices -/

/-- Vertically shifted configuration center $((x, y + C j w^2), \theta)$ obtained from
$\omega = ((x, y), \theta)$ at integer shift index $j$ and scale $w$. -/
@[expose] noncomputable def shiftedConfig (C w : ℝ) (ω : EuclideanSpace ℝ (Fin 2) × ℝ) (j : ℤ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (planarPoint (ω.1 0) (ω.1 1 + C * (j : ℝ) * w ^ 2), ω.2)

/-- Definitional expansion of `Papers.arxiv_2511_10509.shiftedConfig`. -/
theorem shiftedConfig_def (C w : ℝ) (ω : EuclideanSpace ℝ (Fin 2) × ℝ) (j : ℤ) :
    shiftedConfig C w ω j = (planarPoint (ω.1 0) (ω.1 1 + C * (j : ℝ) * w ^ 2), ω.2) := rfl

@[simp, grind =]
theorem shiftedConfig_fst_zero (C w : ℝ) (ω : EuclideanSpace ℝ (Fin 2) × ℝ) (j : ℤ) :
    (shiftedConfig C w ω j).1 0 = ω.1 0 := by
  rw [shiftedConfig_def, planarPoint_apply_zero]

@[simp, grind =]
theorem shiftedConfig_fst_one (C w : ℝ) (ω : EuclideanSpace ℝ (Fin 2) × ℝ) (j : ℤ) :
    (shiftedConfig C w ω j).1 1 = ω.1 1 + C * (j : ℝ) * w ^ 2 := by
  rw [shiftedConfig_def, planarPoint_apply_one]

@[simp, grind =]
theorem shiftedConfig_snd (C w : ℝ) (ω : EuclideanSpace ℝ (Fin 2) × ℝ) (j : ℤ) :
    (shiftedConfig C w ω j).2 = ω.2 := rfl

/-- Symmetric integer index finset $\{j \in \mathbb{Z} : |j| \le \lfloor w^{-1} \rfloor\}$
indexing vertical translations at scale $w$. -/
@[expose] noncomputable def shiftIndices (w : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊w⁻¹⌋₊ : ℤ) (⌊w⁻¹⌋₊ : ℤ)

/-- Definitional expansion of `Papers.arxiv_2511_10509.shiftIndices`. -/
theorem shiftIndices_def (w : ℝ) :
    shiftIndices w = Finset.Icc (-⌊w⁻¹⌋₊ : ℤ) (⌊w⁻¹⌋₊ : ℤ) := rfl

@[simp, grind =]
theorem mem_shiftIndices_iff {w : ℝ} {j : ℤ} :
    j ∈ shiftIndices w ↔ -(⌊w⁻¹⌋₊ : ℤ) ≤ j ∧ j ≤ (⌊w⁻¹⌋₊ : ℤ) := by
  rw [shiftIndices_def, Finset.mem_Icc]

/-- For $w > 0$, `Papers.arxiv_2511_10509.shiftIndices w` has cardinality at least $w^{-1}$. -/
theorem card_shiftIndices_ge {w : ℝ} (hw : 0 < w) : w⁻¹ ≤ (shiftIndices w).card := by
  let m : ℕ := ⌊w⁻¹⌋₊
  have hcard : (shiftIndices w).card = 2 * m + 1 := by
    rw [shiftIndices_def, Int.card_Icc]
    change ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1
    omega
  rw [hcard]
  push_cast
  rcases le_or_gt w 1 with hw1 | hw1
  · have hinv : 1 ≤ w⁻¹ := (one_le_inv₀ hw).mpr hw1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_floor (by norm_num [hinv] : ((1 : ℕ) : ℝ) ≤ w⁻¹)
    have hlt : w⁻¹ < (m : ℝ) + 1 := Nat.lt_floor_add_one w⁻¹
    linarith
  · have hinv : w⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw1
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith

private lemma abs_cast_le_inv_of_mem_shiftIndices {w : ℝ} (hw : 0 < w) {j : ℤ}
    (hj : j ∈ shiftIndices w) : |(j : ℝ)| ≤ w⁻¹ := by
  rcases mem_shiftIndices_iff.mp hj with ⟨hlo, hhi⟩
  have hlo' : -((⌊w⁻¹⌋₊ : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlo
  have hhi' : (j : ℝ) ≤ ((⌊w⁻¹⌋₊ : ℕ) : ℝ) := by exact_mod_cast hhi
  have hfl : ((⌊w⁻¹⌋₊ : ℕ) : ℝ) ≤ w⁻¹ := Nat.floor_le (inv_nonneg.mpr hw.le)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_five_shift_le {w : ℝ} (hw : 0 < w) {j : ℤ} (hj : j ∈ shiftIndices w) :
    |5 * (j : ℝ) * w ^ 2| ≤ 5 * w := by
  have hj_abs : |(j : ℝ)| ≤ w⁻¹ := abs_cast_le_inv_of_mem_shiftIndices hw hj
  calc |5 * (j : ℝ) * w ^ 2|
      = 5 * |(j : ℝ)| * w ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
          abs_of_nonneg (sq_nonneg w)]
    _ ≤ 5 * w⁻¹ * w ^ 2 := by gcongr
    _ = 5 * w := by
        have hw_ne : w ≠ 0 := hw.ne'
        field_simp

/-! ### Self-affine configuration union and three-case separation -/

/-- Self-affine union configuration
$\tilde{X} = \bigcup_{\omega_1 \in X_1} \bigcup_{|j| \le \lfloor w^{-1} \rfloor}
\psi^{(w)}_{\omega_{1, j}}(X)$ at vertical-shift constant $C$ and scale $w$. -/
@[expose] noncomputable def amplifiedConfig (C w : ℝ)
    (X₁ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  X₁.biUnion fun ω₁ ↦
    (shiftIndices w).biUnion fun j ↦
      X.image (shearRescale w (shiftedConfig C w ω₁ j))

/-- Definitional expansion of `Papers.arxiv_2511_10509.amplifiedConfig`. -/
theorem amplifiedConfig_def (C w : ℝ)
    (X₁ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    amplifiedConfig C w X₁ X =
      X₁.biUnion fun ω₁ ↦
        (shiftIndices w).biUnion fun j ↦
          X.image (shearRescale w (shiftedConfig C w ω₁ j)) := rfl

@[simp, grind =]
theorem mem_amplifiedConfig_iff {C w : ℝ}
    {X₁ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {z : EuclideanSpace ℝ (Fin 2) × ℝ} :
    z ∈ amplifiedConfig C w X₁ X ↔
      ∃ ω₁ ∈ X₁, ∃ j ∈ shiftIndices w, ∃ ω ∈ X,
        shearRescale w (shiftedConfig C w ω₁ j) ω = z := by
  simp [amplifiedConfig_def]

/-- For $0 < w$ with $100 w < 1$, if every center in $X_1$ lies in
$[-1/2, 1/2] \times [-1/4, 1/4] \times [-1/2, 1/2]$ and $X \subseteq \Omega$, then
`Papers.arxiv_2511_10509.amplifiedConfig 5 w X₁ X` is contained in $\Omega$. -/
theorem amplifiedConfig_subset_configSpace {w : ℝ}
    {X₁ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hw : 0 < w) (hw100 : 100 * w < 1)
    (hX₁_box : ∀ ω₁ ∈ X₁, |ω₁.1 0| ≤ 1 / 2 ∧ |ω₁.1 1| ≤ 1 / 4 ∧ |ω₁.2| ≤ 1 / 2)
    (hX : (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace) :
    (amplifiedConfig 5 w X₁ X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace := by
  intro z hz
  rw [Finset.mem_coe, mem_amplifiedConfig_iff] at hz
  rcases hz with ⟨ω₁, hω₁, j, hj, ω, hω, rfl⟩
  rcases hX₁_box ω₁ hω₁ with ⟨hx₁, hy₁, hθ₁⟩
  have hshift : |5 * (j : ℝ) * w ^ 2| ≤ 5 * w := abs_five_shift_le hw hj
  apply shearRescale_mem_configSpace hw.le (by linarith)
  · simpa using hx₁
  · rw [shiftedConfig_fst_one]
    have htri := abs_add_le (ω₁.1 1) (5 * (j : ℝ) * w ^ 2)
    linarith
  · simpa using hθ₁
  · exact hX hω

private lemma abs_vert_perturbation_le {w : ℝ} (hw : 0 < w) (hw100 : 100 * w < 1)
    {ω₁ ω : EuclideanSpace ℝ (Fin 2) × ℝ} (hθ₁ : |ω₁.2| ≤ 1 / 2) (hω : ω ∈ configSpace)
    {j : ℤ} (hj : j ∈ shiftIndices w) :
    |5 * (j : ℝ) * w ^ 2 + w * ω₁.2 * ω.1 0 + w ^ 2 * ω.1 1| ≤ 6 * w := by
  rcases mem_configSpace_iff.mp hω with ⟨hx, hy, -⟩
  have hx_abs : |ω.1 0| ≤ 1 := abs_le.mpr hx
  have hy_abs : |ω.1 1| ≤ 1 := abs_le.mpr hy
  have hshift : |5 * (j : ℝ) * w ^ 2| ≤ 5 * w := abs_five_shift_le hw hj
  have hterm2 : |w * ω₁.2 * ω.1 0| ≤ (1 / 2) * w := by
    rw [abs_mul, abs_mul, abs_of_pos hw, mul_assoc]
    have hmul : |ω₁.2| * |ω.1 0| ≤ 1 / 2 := by
      simpa using mul_le_mul hθ₁ hx_abs (abs_nonneg _) (by norm_num)
    have hwmul := mul_le_mul_of_nonneg_left hmul hw.le
    linarith
  have hterm3 : |w ^ 2 * ω.1 1| ≤ (1 / 2) * w := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg w)]
    have h1 : w ^ 2 * |ω.1 1| ≤ w ^ 2 * 1 := mul_le_mul_of_nonneg_left hy_abs (sq_nonneg w)
    have h2 : w * w ≤ w * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hw.le
    have hsq : w ^ 2 = w * w := sq w
    linarith
  have htri1 := abs_add_le (5 * (j : ℝ) * w ^ 2 + w * ω₁.2 * ω.1 0) (w ^ 2 * ω.1 1)
  have htri2 := abs_add_le (5 * (j : ℝ) * w ^ 2) (w * ω₁.2 * ω.1 0)
  linarith

/-- Across distinct outer-shift index pairs $(\omega_1, j) \neq (\omega_1', j')$, any two rescaled
elements of $X \subseteq \Omega$ under `Papers.arxiv_2511_10509.shiftedConfig 5 w` have vertical
distance at least $w^2$. -/
theorem vertDist_shearRescale_shiftedConfig_ge_sq {w : ℝ}
    {X₁ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hw : 0 < w) (hw100 : 100 * w < 1)
    (hX₁_box : ∀ ω₁ ∈ X₁, |ω₁.1 0| ≤ 1 / 2 ∧ |ω₁.1 1| ≤ 1 / 4 ∧ |ω₁.2| ≤ 1 / 2)
    (hX₁_sep : IsVertSeparated (25 * w) X₁)
    (hX : (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace)
    {ω₁ ω₁' : EuclideanSpace ℝ (Fin 2) × ℝ} (hω₁ : ω₁ ∈ X₁) (hω₁' : ω₁' ∈ X₁)
    {j j' : ℤ} (hj : j ∈ shiftIndices w) (hj' : j' ∈ shiftIndices w)
    (hne : (ω₁, j) ≠ (ω₁', j'))
    {ω ω' : EuclideanSpace ℝ (Fin 2) × ℝ} (hω : ω ∈ X) (hω' : ω' ∈ X) :
    w ^ 2 ≤
      vertDist (shearRescale w (shiftedConfig 5 w ω₁ j) ω)
        (shearRescale w (shiftedConfig 5 w ω₁' j') ω') := by
  by_cases hω₁_eq : ω₁ = ω₁'
  · subst hω₁_eq
    have hj_ne : j ≠ j' := fun h ↦ hne (congrArg (Prod.mk ω₁) h)
    have hj_diff : (1 : ℝ) ≤ |(j : ℝ) - (j' : ℝ)| := by
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have hle : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hvd4 : vertDist ω ω' ≤ 4 := vertDist_le_four (hX hω) (hX hω')
    rw [vertDist_def] at hvd4 ⊢
    simp only [shearRescale_fst, shearRescale_snd, shearRescalePlane_zero, shearRescalePlane_one,
      shiftedConfig_fst_zero, shiftedConfig_fst_one, shiftedConfig_snd]
    let u : ℝ := 5 * ((j : ℝ) - (j' : ℝ))
    let v : ℝ := ω.1 1 - ω'.1 1 - ω'.2 * (ω.1 0 - ω'.1 0)
    have halg : ω₁.1 1 + 5 * (j : ℝ) * w ^ 2 + w * ω₁.2 * ω.1 0 + w ^ 2 * ω.1 1 -
        (ω₁.1 1 + 5 * (j' : ℝ) * w ^ 2 + w * ω₁.2 * ω'.1 0 + w ^ 2 * ω'.1 1) -
        (ω₁.2 + w * ω'.2) * (ω₁.1 0 + w * ω.1 0 - (ω₁.1 0 + w * ω'.1 0)) =
        w ^ 2 * (u + v) := by
      dsimp only [u, v]
      ring
    rw [halg, abs_mul, abs_of_nonneg (sq_nonneg w)]
    have hu : 5 ≤ |u| := by
      dsimp only [u]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      linarith
    have huv : 1 ≤ |u + v| := by
      have htri := abs_add_le (u + v) (-v)
      rw [add_neg_cancel_right, abs_neg] at htri
      linarith
    exact le_mul_of_one_le_right (sq_nonneg w) huv
  · have hbase : 25 * w ≤ vertDist ω₁ ω₁' := hX₁_sep ω₁ hω₁ ω₁' hω₁' hω₁_eq
    rcases hX₁_box ω₁ hω₁ with ⟨hx₁, -, hθ₁⟩
    rcases hX₁_box ω₁' hω₁' with ⟨hx₁', -, hθ₁'⟩
    rcases mem_configSpace_iff.mp (hX hω) with ⟨hx, -, -⟩
    rcases mem_configSpace_iff.mp (hX hω') with ⟨hx', -, hθ'⟩
    have hdy := abs_vert_perturbation_le hw hw100 hθ₁ (hX hω) hj
    have hdy' := abs_vert_perturbation_le hw hw100 hθ₁' (hX hω') hj'
    let A : ℝ := ω₁.1 1 - ω₁'.1 1 - ω₁'.2 * (ω₁.1 0 - ω₁'.1 0)
    let dy : ℝ := 5 * (j : ℝ) * w ^ 2 + w * ω₁.2 * ω.1 0 + w ^ 2 * ω.1 1
    let dy' : ℝ := 5 * (j' : ℝ) * w ^ 2 + w * ω₁'.2 * ω'.1 0 + w ^ 2 * ω'.1 1
    rw [vertDist_def] at hbase ⊢
    simp only [shearRescale_fst, shearRescale_snd, shearRescalePlane_zero, shearRescalePlane_one,
      shiftedConfig_fst_zero, shiftedConfig_fst_one, shiftedConfig_snd]
    let E : ℝ := dy - dy' - w * ω'.2 * (ω₁.1 0 - ω₁'.1 0) -
        (ω₁'.2 + w * ω'.2) * (w * (ω.1 0 - ω'.1 0))
    have halg : ω₁.1 1 + 5 * (j : ℝ) * w ^ 2 + w * ω₁.2 * ω.1 0 + w ^ 2 * ω.1 1 -
        (ω₁'.1 1 + 5 * (j' : ℝ) * w ^ 2 + w * ω₁'.2 * ω'.1 0 + w ^ 2 * ω'.1 1) -
        (ω₁'.2 + w * ω'.2) * (ω₁.1 0 + w * ω.1 0 - (ω₁'.1 0 + w * ω'.1 0)) = A + E := by
      dsimp only [A, E, dy, dy']
      ring
    rw [halg]
    have hx₁_diff : |ω₁.1 0 - ω₁'.1 0| ≤ 1 := by
      have h1 := abs_le.mp hx₁
      have h2 := abs_le.mp hx₁'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hθ'_abs : |ω'.2| ≤ 1 := abs_le.mpr hθ'
    have hx_diff : |ω.1 0 - ω'.1 0| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩
    have hθ_sum : |ω₁'.2 + w * ω'.2| ≤ 1 := by
      have htri := abs_add_le ω₁'.2 (w * ω'.2)
      have hwθ : |w * ω'.2| ≤ w := by
        rw [abs_mul, abs_of_pos hw]
        simpa using mul_le_mul_of_nonneg_left hθ'_abs hw.le
      linarith
    have he3 : |w * ω'.2 * (ω₁.1 0 - ω₁'.1 0)| ≤ w := by
      rw [abs_mul, abs_mul, abs_of_pos hw, mul_assoc]
      have hm : |ω'.2| * |ω₁.1 0 - ω₁'.1 0| ≤ 1 := by
        simpa using mul_le_mul hθ'_abs hx₁_diff (abs_nonneg _) zero_le_one
      simpa using mul_le_mul_of_nonneg_left hm hw.le
    have he4 : |(ω₁'.2 + w * ω'.2) * (w * (ω.1 0 - ω'.1 0))| ≤ 2 * w := by
      rw [abs_mul, abs_mul, abs_of_pos hw]
      have hwx : w * |ω.1 0 - ω'.1 0| ≤ 2 * w := by
        linarith [mul_le_mul_of_nonneg_left hx_diff hw.le]
      simpa using mul_le_mul hθ_sum hwx (by positivity) zero_le_one
    have hE : |E| ≤ 15 * w := by
      dsimp only [E]
      have ht1 := abs_sub (dy - dy' - w * ω'.2 * (ω₁.1 0 - ω₁'.1 0))
        ((ω₁'.2 + w * ω'.2) * (w * (ω.1 0 - ω'.1 0)))
      have ht2 := abs_sub (dy - dy') (w * ω'.2 * (ω₁.1 0 - ω₁'.1 0))
      have ht3 := abs_sub dy dy'
      linarith
    have htri := abs_add_le (A + E) (-E)
    rw [add_neg_cancel_right, abs_neg] at htri
    change 25 * w ≤ |A| at hbase
    have hw_sq_le : w ^ 2 ≤ w := by
      calc w ^ 2 = w * w := sq w
        _ ≤ w * 1 := mul_le_mul_of_nonneg_left (by linarith) hw.le
        _ = w := mul_one w
    linarith

/-- If $0 < w$, $100 w < 1$, $X_1 \subseteq [-1/2, 1/2] \times [-1/4, 1/4] \times [-1/2, 1/2]$
is $(25 w)$-vertically separated, and $X \subseteq \Omega$ is $\delta_0$-vertically separated, then
`Papers.arxiv_2511_10509.amplifiedConfig 5 w X₁ X` is $(w^2 \min(\delta_0, 1))$-vertically
separated. -/
theorem isVertSeparated_amplifiedConfig {w δ₀ : ℝ}
    {X₁ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hw : 0 < w) (hw100 : 100 * w < 1)
    (hX₁_box : ∀ ω₁ ∈ X₁, |ω₁.1 0| ≤ 1 / 2 ∧ |ω₁.1 1| ≤ 1 / 4 ∧ |ω₁.2| ≤ 1 / 2)
    (hX₁_sep : IsVertSeparated (25 * w) X₁)
    (hX : (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace)
    (hX_sep : IsVertSeparated δ₀ X) :
    IsVertSeparated (w ^ 2 * min δ₀ 1) (amplifiedConfig 5 w X₁ X) := by
  rw [isVertSeparated_iff]
  intro z hz z' hz' hne
  rcases mem_amplifiedConfig_iff.mp hz with ⟨ω₁, hω₁, j, hj, ω, hω, rfl⟩
  rcases mem_amplifiedConfig_iff.mp hz' with ⟨ω₁', hω₁', j', hj', ω', hω', rfl⟩
  by_cases hpair : (ω₁, j) = (ω₁', j')
  · rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
    have hω_ne : ω ≠ ω' := fun h ↦ hne (congrArg _ h)
    rw [vertDist_shearRescale]
    exact mul_le_mul_of_nonneg_left ((min_le_left δ₀ 1).trans (hX_sep ω hω ω' hω' hω_ne))
      (sq_nonneg w)
  · have hge := vertDist_shearRescale_shiftedConfig_ge_sq hw hw100 hX₁_box hX₁_sep hX
      hω₁ hω₁' hj hj' hpair hω hω'
    calc w ^ 2 * min δ₀ 1
        ≤ w ^ 2 * 1 := mul_le_mul_of_nonneg_left (min_le_right δ₀ 1) (sq_nonneg w)
      _ = w ^ 2 := mul_one _
      _ ≤ vertDist (shearRescale w (shiftedConfig 5 w ω₁ j) ω)
            (shearRescale w (shiftedConfig 5 w ω₁' j') ω') := hge

/-- Under $0 < w$, $100 w < 1$, $X_1 \subseteq [-1/2, 1/2] \times [-1/4, 1/4] \times [-1/2, 1/2]$
with $(25 w)$-vertical separation, and $X \subseteq \Omega$, the shear-rescaled copies in
`Papers.arxiv_2511_10509.amplifiedConfig 5 w X₁ X` are pairwise disjoint and have total
cardinality $|X_1| \cdot |\mathrm{shiftIndices}(w)| \cdot |X|$. -/
theorem card_amplifiedConfig {w : ℝ}
    {X₁ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hw : 0 < w) (hw100 : 100 * w < 1)
    (hX₁_box : ∀ ω₁ ∈ X₁, |ω₁.1 0| ≤ 1 / 2 ∧ |ω₁.1 1| ≤ 1 / 4 ∧ |ω₁.2| ≤ 1 / 2)
    (hX₁_sep : IsVertSeparated (25 * w) X₁)
    (hX : (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace) :
    (amplifiedConfig 5 w X₁ X).card = X₁.card * (shiftIndices w).card * X.card := by
  have hw2 : 0 < w ^ 2 := pow_pos hw 2
  rw [amplifiedConfig_def, Finset.card_biUnion]
  · have dinner : ∀ ω₁ ∈ X₁,
        ((shiftIndices w).biUnion fun j ↦
          X.image (shearRescale w (shiftedConfig 5 w ω₁ j))).card =
          (shiftIndices w).card * X.card := by
      intro ω₁ hω₁
      rw [Finset.card_biUnion]
      · have himg : ∀ j ∈ shiftIndices w,
            (X.image (shearRescale w (shiftedConfig 5 w ω₁ j))).card = X.card :=
          fun j _ ↦ Finset.card_image_of_injective X (shearRescale_injective hw.ne' _)
        rw [Finset.sum_congr rfl himg, Finset.sum_const, smul_eq_mul]
      · intro j hj j' hj' hj_ne
        rw [Function.onFun, Finset.disjoint_left]
        intro z hz hz'
        rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
        rcases Finset.mem_image.mp hz' with ⟨ω', hω', heq⟩
        have hpair : (ω₁, j) ≠ (ω₁, j') := fun h ↦ hj_ne (Prod.ext_iff.mp h).2
        have hge := vertDist_shearRescale_shiftedConfig_ge_sq hw hw100 hX₁_box hX₁_sep hX
          hω₁ hω₁ (Finset.mem_coe.mp hj) (Finset.mem_coe.mp hj') hpair hω hω'
        rw [heq, vertDist_self] at hge
        linarith
    rw [Finset.sum_congr rfl dinner, Finset.sum_const, smul_eq_mul, mul_assoc]
  · intro ω₁ hω₁ ω₁' hω₁' hω₁_ne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_biUnion, Finset.mem_image] at hz hz'
    rcases hz with ⟨j, hj, ω, hω, rfl⟩
    rcases hz' with ⟨j', hj', ω', hω', heq⟩
    have hpair : (ω₁, j) ≠ (ω₁', j') := fun h ↦ hω₁_ne (Prod.ext_iff.mp h).1
    have hge := vertDist_shearRescale_shiftedConfig_ge_sq hw hw100 hX₁_box hX₁_sep hX
      (Finset.mem_coe.mp hω₁) (Finset.mem_coe.mp hω₁') hj hj' hpair hω hω'
    rw [heq, vertDist_self] at hge
    linarith

/-! ### Sharp recursive extremal bound and counterexample without scale guard -/

/-- Recursive extremal amplification bound: there exists $C_2 \ge 1$ (namely $C_2 = 100$) such that
for all $w, \delta \in (0, 1)$ satisfying $C_2 w < 1$ and $\delta \le w^2$,
$n(\delta) \ge w^{-1} n(C_2 w) n(\delta / w^2)$. -/
theorem exists_const_maxConfigCard_rescale :
    ∃ C₂ ≥ (1 : ℝ), ∀ w ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      C₂ * w < 1 → δ ≤ w ^ 2 →
        (maxConfigCard δ : ℝ) ≥
          w⁻¹ * (maxConfigCard (C₂ * w) : ℝ) * (maxConfigCard (δ / w ^ 2) : ℝ) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w hw δ hδ hw100 hδw
  have hw0 : 0 < w := hw.1
  have hδ0 : 0 < δ := hδ.1
  have hw2 : 0 < w ^ 2 := pow_pos hw0 2
  obtain ⟨X₀, hX₀, hX₀_sep, hX₀_card⟩ :=
    exists_config_card_eq_maxConfigCard (by positivity : 0 < 100 * w)
  let ω₀ : EuclideanSpace ℝ (Fin 2) × ℝ := (planarPoint 0 0, 0)
  let X₁ : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) := X₀.image (shearRescale (1 / 2) ω₀)
  have hX₁_card : X₁.card = maxConfigCard (100 * w) := by
    rw [Finset.card_image_of_injective X₀ (shearRescale_injective (by norm_num) ω₀), hX₀_card]
  have hX₁_box : ∀ ω₁ ∈ X₁, |ω₁.1 0| ≤ 1 / 2 ∧ |ω₁.1 1| ≤ 1 / 4 ∧ |ω₁.2| ≤ 1 / 2 := by
    intro ω₁ hω₁
    rcases Finset.mem_image.mp hω₁ with ⟨u, hu, rfl⟩
    rcases mem_configSpace_iff.mp (hX₀ hu) with ⟨hx, hy, hθ⟩
    simp only [ω₀, shearRescale_fst, shearRescale_snd, shearRescalePlane_zero,
      shearRescalePlane_one, planarPoint_apply_zero, planarPoint_apply_one]
    refine ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
  have hX₁_sep : IsVertSeparated (25 * w) X₁ := by
    have hsep := isVertSeparated_image_shearRescale (w := 1 / 2) (ω₀ := ω₀) hX₀_sep
    have heq : (1 / 2 : ℝ) ^ 2 * (100 * w) = 25 * w := by ring
    rwa [heq] at hsep
  obtain ⟨X, hX, hX_sep, hX_card⟩ := exists_config_card_eq_maxConfigCard (div_pos hδ0 hw2)
  let Y : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) := amplifiedConfig 5 w X₁ X
  have hY_sub : (Y : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace :=
    amplifiedConfig_subset_configSpace hw0 hw100 hX₁_box hX
  have hY_sep : IsVertSeparated δ Y := by
    have hsep := isVertSeparated_amplifiedConfig hw0 hw100 hX₁_box hX₁_sep hX hX_sep
    have hdiv_le : δ / w ^ 2 ≤ 1 := (div_le_one hw2).mpr hδw
    have hmin : w ^ 2 * min (δ / w ^ 2) 1 = δ := by
      rw [min_eq_left hdiv_le, mul_div_cancel₀ δ hw2.ne']
    rwa [hmin] at hsep
  have hY_le : Y.card ≤ maxConfigCard δ := le_maxConfigCard hδ0 hY_sub hY_sep
  have hY_card : Y.card = X₁.card * (shiftIndices w).card * X.card :=
    card_amplifiedConfig hw0 hw100 hX₁_box hX₁_sep hX
  have hshift_ge : w⁻¹ ≤ ((shiftIndices w).card : ℝ) := card_shiftIndices_ge hw0
  have hcast_le : (Y.card : ℝ) ≤ (maxConfigCard δ : ℝ) := by exact_mod_cast hY_le
  rw [hY_card, hX₁_card, hX_card] at hcast_le
  push_cast at hcast_le
  have hprod :
      w⁻¹ * (maxConfigCard (100 * w) : ℝ) * (maxConfigCard (δ / w ^ 2) : ℝ) ≤
        (maxConfigCard (100 * w) : ℝ) * ((shiftIndices w).card : ℝ) *
          (maxConfigCard (δ / w ^ 2) : ℝ) := by
    calc w⁻¹ * (maxConfigCard (100 * w) : ℝ) * (maxConfigCard (δ / w ^ 2) : ℝ)
        = (maxConfigCard (100 * w) : ℝ) * w⁻¹ * (maxConfigCard (δ / w ^ 2) : ℝ) := by ring
      _ ≤ (maxConfigCard (100 * w) : ℝ) * ((shiftIndices w).card : ℝ) *
            (maxConfigCard (δ / w ^ 2) : ℝ) := by
          gcongr
  exact hprod.trans hcast_le

/-- Without an upper scale condition such as $C_2 w < 1$, no constant $C_2 \ge 1$ satisfies
$n(\delta) \ge w^{-1} n(C_2 w) n(\delta / w^2)$ for all $w, \delta \in (0, 1)$ with
$\delta \le w^2$. -/
theorem not_exists_const_maxConfigCard_rescale_unrestricted :
    ¬ ∃ C₂ ≥ (1 : ℝ), ∀ w ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      δ ≤ w ^ 2 →
        (maxConfigCard δ : ℝ) ≥
          w⁻¹ * (maxConfigCard (C₂ * w) : ℝ) * (maxConfigCard (δ / w ^ 2) : ℝ) := by
  classical
  rintro ⟨C₂, hC₂, hrec⟩
  have hex : ∃ n : ℕ, ∃ t ∈ Set.Ico (1 / 2 : ℝ) 1, maxConfigCard t = n :=
    ⟨maxConfigCard (1 / 2), 1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩
  let L : ℕ := Nat.find hex
  obtain ⟨t₀, ht₀, ht₀_eq⟩ : ∃ t ∈ Set.Ico (1 / 2 : ℝ) 1, maxConfigCard t = L :=
    Nat.find_spec hex
  have ht₀_min : ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, L ≤ maxConfigCard t :=
    fun t ht ↦ Nat.find_min' hex ⟨t, ht, rfl⟩
  have ht₀_pos : 0 < t₀ := by linarith [ht₀.1]
  have hL_ge : 2 ≤ L := by
    rw [← ht₀_eq]
    exact two_le_maxConfigCard ht₀_pos (by linarith [ht₀.2])
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (by omega : 0 < L)
  let s : ℝ := Real.sqrt t₀
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht₀_pos
  have hs_sq : s ^ 2 = t₀ := Real.sq_sqrt ht₀_pos.le
  have hs_lt_one : s < 1 := by nlinarith [ht₀.2]
  let w : ℝ := Real.sqrt s
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hs_pos
  have hw_sq : w ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hw_lt_one : w < 1 := by nlinarith
  let δ : ℝ := w ^ 3
  have hδ_pos : 0 < δ := pow_pos hw_pos 3
  have hδ_le_w2 : δ ≤ w ^ 2 := by
    dsimp only [δ]
    nlinarith
  have hδ_lt_one : δ < 1 := by
    dsimp only [δ]
    nlinarith
  have ht₀_le_δ : t₀ ≤ δ := by
    have hw4 : w ^ 4 = t₀ := by nlinarith
    dsimp only [δ]
    nlinarith [hδ_pos]
  have hδ_Ico : δ ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨ht₀.1.trans ht₀_le_δ, hδ_lt_one⟩
  have hcard_δ : maxConfigCard δ = L :=
    le_antisymm (ht₀_eq ▸ maxConfigCard_anti ht₀_pos ht₀_le_δ) (ht₀_min δ hδ_Ico)
  have hdiv_eq : δ / w ^ 2 = w := by
    dsimp only [δ]
    have hw2_ne : w ^ 2 ≠ 0 := (pow_pos hw_pos 2).ne'
    field_simp
  have ht₀_le_div : t₀ ≤ δ / w ^ 2 := by
    rw [hdiv_eq]
    nlinarith
  have hdiv_Ico : δ / w ^ 2 ∈ Set.Ico (1 / 2 : ℝ) 1 := by
    refine ⟨ht₀.1.trans ht₀_le_div, ?_⟩
    rw [hdiv_eq]
    exact hw_lt_one
  have hcard_div : maxConfigCard (δ / w ^ 2) = L :=
    le_antisymm (ht₀_eq ▸ maxConfigCard_anti ht₀_pos ht₀_le_div) (ht₀_min (δ / w ^ 2) hdiv_Ico)
  have hCw_pos : 0 < C₂ * w := mul_pos (by linarith) hw_pos
  have hCw_ge : (1 : ℝ) ≤ (maxConfigCard (C₂ * w) : ℝ) := by
    exact_mod_cast one_le_maxConfigCard hCw_pos
  have hineq := hrec w ⟨hw_pos, hw_lt_one⟩ δ ⟨hδ_pos, hδ_lt_one⟩ hδ_le_w2
  rw [hcard_δ, hcard_div] at hineq
  have hmul : w * (w⁻¹ * (maxConfigCard (C₂ * w) : ℝ) * (L : ℝ)) ≤ w * (L : ℝ) :=
    mul_le_mul_of_nonneg_left hineq hw_pos.le
  have hcancel : w * (w⁻¹ * (maxConfigCard (C₂ * w) : ℝ) * (L : ℝ)) =
      (maxConfigCard (C₂ * w) : ℝ) * (L : ℝ) := by
    have hw_ne : w ≠ 0 := hw_pos.ne'
    field_simp
  rw [hcancel] at hmul
  nlinarith

end Papers.arxiv_2511_10509

end
