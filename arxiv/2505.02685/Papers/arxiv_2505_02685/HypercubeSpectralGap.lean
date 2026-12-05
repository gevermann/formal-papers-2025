module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yumou Fei and Renato Ferreira Pinto Jr., "On the Spectral Expansion of Monotone Subsets of the
Hypercube", arXiv:2505.02685v2 (submitted 2026-07-03, updated 2026-07-07),
https://arxiv.org/abs/2505.02685. Original paper copyright (c) 2025-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2505_02685.DirectedSpectral

/-!
# Dynamical Spectral Gap and Directed Poincaré Inequalities for the Hypercube

Formalization of the unweighted directed hypercube $H_n = (\{0, 1\}^n, w)$, its coordinate-wise
Laplacian and Dirichlet energy decompositions, the positive correlation between distinct coordinate
directions via the four-point inequality on 2-dimensional subcubes, the exact dynamical spectral
gap $\lambda^-(H_n) = 1$, the directed $L^2$-Poincaré inequality
$\mathrm{dist}_2^{\mathrm{mono}}(f)^2 \le \|f - P_\infty f\|_2^2 \le \mathcal{E}^-(f)$, and the
reverse directed Poincaré inequality $\frac{1}{n} \mathcal{E}^-(f) \le
\mathrm{dist}_2^{\mathrm{mono}}(f)^2$, all under standard Lean axioms.

## Main declarations

- **Directed hypercube $H_n$**: `directedHypercubeWeight`, `directedHypercubeWeight_nonneg`,
  `directedHypercubeWeight_eq_one_iff`, `directedHypercubeWeight_pos_iff`,
  `directedHypercubeWeight_eq_one_iff_hamming`, `isGraphMonotone_directedHypercube_iff`,
  `dirEnergy_directedHypercube_eq_upwardEnergy`.
- **Coordinate decomposition**: `coordDirLaplacian`, `coordDirLaplacian_apply`, `coordDirEnergy`,
  `dirLaplacian_directedHypercube_eq_sum`, `dirEnergy_directedHypercube_eq_sum`,
  `norm_coordDirLaplacian_sq_eq`.
- **Positive correlation & dynamical spectral gap**: `posPart_sub_mul_posPart_sub_nonneg`,
  `inner_coordDirLaplacian_nonneg`, `dirEnergy_le_norm_dirLaplacian_sq_directedHypercube`,
  `one_le_dynSpectralGap_directedHypercube`, `dynSpectralGap_directedHypercube`.
- **Directed and reverse directed Poincaré inequalities**:
  `distToMono_sq_le_norm_sub_monotoneEquilibrium_sq`,
  `norm_sub_monotoneEquilibrium_sq_le_upwardEnergy`, `distToMono_sq_le_upwardEnergy`,
  `maxTotalWeightedDeg_directedHypercube`, `upwardEnergy_le_mul_distToMono_sq`,
  `inv_mul_upwardEnergy_le_distToMono_sq`.

## Source correspondence

`main.tex`:
- Section 1 (`\label{thm:directed}`): `distToMono_sq_le_upwardEnergy`.
- Section 5 (`\label{sec:directed-gap-of-hypercube}`):
  - Unweighted directed hypercube $H_n$: `directedHypercubeWeight`,
    `directedHypercubeWeight_eq_one_iff_hamming`, `isGraphMonotone_directedHypercube_iff`,
    `dirEnergy_directedHypercube_eq_upwardEnergy`.
  - Coordinate-wise decomposition: `coordDirLaplacian`, `coordDirEnergy`,
    `dirLaplacian_directedHypercube_eq_sum`, `dirEnergy_directedHypercube_eq_sum`,
    `norm_coordDirLaplacian_sq_eq`.
  - `\label{claim:i-j}`: `inner_coordDirLaplacian_nonneg`.
  - `\label{thm:directed-poincare-hn}`: `dirEnergy_le_norm_dirLaplacian_sq_directedHypercube`,
    `one_le_dynSpectralGap_directedHypercube`, `dynSpectralGap_directedHypercube`.
  - `\label{cor:directed-poincare}`: `distToMono_sq_le_norm_sub_monotoneEquilibrium_sq`,
    `norm_sub_monotoneEquilibrium_sq_le_upwardEnergy`, `distToMono_sq_le_upwardEnergy`.
- Section 6.1 (`\label{cor:reverse-directed-Poincare-cube}`):
  `maxTotalWeightedDeg_directedHypercube`, `upwardEnergy_le_mul_distToMono_sq`,
  `inv_mul_upwardEnergy_le_distToMono_sq`.
- Appendix (`\label{lemma:abcd}`): `posPart_sub_mul_posPart_sub_nonneg`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02685

open BooleanFunction
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Private Hypercube and Uniform $L^2$ Helpers -/

section Helpers
variable {n : ℕ}

private lemma sum_boolCube_eq_univ (F : (Fin n → Bool) → ℝ) :
    (@Finset.sum (Fin n → Bool) ℝ _ (@Finset.univ (Fin n → Bool) instFintypeBoolCube) F) =
      ∑ x : Fin n → Bool, F x := by
  congr 1; ext x; simp [@Finset.mem_univ _ instFintypeBoolCube]

private lemma cubeExpect_eq_sum_div (F : (Fin n → Bool) → ℝ) :
    cubeExpect F = (∑ x : Fin n → Bool, F x) / (2 : ℝ) ^ n := by
  rw [cubeExpect_def, sum_boolCube_eq_univ, Fintype.card_fin]

private lemma card_fin_bool_real (n : ℕ) : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
  rw [card_boolCube, Nat.cast_pow, Nat.cast_ofNat]

private lemma uniformL2_inner_eq_cubeExpect (f g : UniformL2 (Fin n → Bool)) :
    ⟪f, g⟫_ℝ = cubeExpect (fun x ↦ f x * g x) := by
  rw [UniformL2.inner_apply, cubeExpect_eq_sum_div, card_fin_bool_real]

private lemma uniformL2_norm_sq_eq_cubeExpect (f : UniformL2 (Fin n → Bool)) :
    ‖f‖ ^ 2 = cubeExpect (fun x ↦ f x ^ 2) := by
  rw [UniformL2.norm_sq_eq, cubeExpect_eq_sum_div, card_fin_bool_real]

private lemma setCoord_comm {i j : Fin n} (hij : i ≠ j) (a b : Bool) (x : Fin n → Bool) :
    setCoord i a (setCoord j b x) = setCoord j b (setCoord i a x) := by
  ext k
  by_cases hki : k = i
  · subst hki; rw [setCoord_same, setCoord_of_ne b _ hij, setCoord_same]
  · by_cases hkj : k = j
    · subst hkj; rw [setCoord_of_ne a _ (Ne.symm hij), setCoord_same, setCoord_same]
    · rw [setCoord_of_ne a _ hki, setCoord_of_ne b _ hkj, setCoord_of_ne b _ hkj,
        setCoord_of_ne a _ hki]

private lemma flipCoord_eq_setCoord_true {i : Fin n} {x : Fin n → Bool} (hx : x i = false) :
    flipCoord i x = setCoord i true x := by
  rw [← setCoord_not_self, hx]; rfl

private lemma flipCoord_eq_setCoord_false {i : Fin n} {x : Fin n → Bool} (hx : x i = true) :
    flipCoord i x = setCoord i false x := by
  rw [← setCoord_not_self, hx]; rfl

private lemma flipCoord_inj_coord {i j : Fin n} {x : Fin n → Bool}
    (h : flipCoord i x = flipCoord j x) : i = j := by
  by_contra hij
  have hi := congrFun h i
  rw [flipCoord_same, flipCoord_of_ne x hij] at hi
  cases hx : x i <;> simp [hx] at hi

private lemma min_zero_sub_sq (a b : ℝ) : min 0 (a - b) ^ 2 = max (b - a) 0 ^ 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [min_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]

private lemma sum_filter_false_eq_half_sum (i : Fin n) {F : (Fin n → Bool) → ℝ}
    (hF : ∀ x, F (flipCoord i x) = F x) :
    2 * (∑ x : Fin n → Bool, if x i = false then F x else 0) = ∑ x : Fin n → Bool, F x := by
  have htrue : (∑ x : Fin n → Bool, if x i = true then F x else 0) =
      ∑ x : Fin n → Bool, if x i = false then F x else 0 := by
    refine Fintype.sum_equiv (flipCoordEquiv i) _ _ fun x ↦ ?_
    simp only [flipCoordEquiv_apply, flipCoord_same, hF x]
    cases hx : x i <;> simp
  have hsplit : (∑ x : Fin n → Bool, F x) =
      (∑ x : Fin n → Bool, if x i = false then F x else 0) +
        ∑ x : Fin n → Bool, if x i = true then F x else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases hx : x i <;> simp
  linarith

end Helpers

/-! ### Unweighted Directed Hypercube $H_n$ -/

section DirectedHypercube

/-- Edge weight function of the unweighted directed hypercube $H_n$: $w(x, y) = 1$ if $y$ is
obtained from $x$ by flipping a single coordinate from `false` to `true`, and $0$ otherwise. -/
def directedHypercubeWeight (n : ℕ) (x y : Fin n → Bool) : ℝ :=
  if ∃ i : Fin n, x i = false ∧ y = setCoord i true x then 1 else 0

/-- Definitional equation for `directedHypercubeWeight`. -/
lemma directedHypercubeWeight_def (n : ℕ) (x y : Fin n → Bool) :
    directedHypercubeWeight n x y =
      if ∃ i : Fin n, x i = false ∧ y = setCoord i true x then 1 else 0 := rfl

/-- The directed hypercube edge weights are non-negative. -/
lemma directedHypercubeWeight_nonneg (n : ℕ) (x y : Fin n → Bool) :
    0 ≤ directedHypercubeWeight n x y := by
  rw [directedHypercubeWeight_def]; split_ifs <;> norm_num

/-- Characterization of unit-weight directed edges in $H_n$. -/
@[simp, grind =] theorem directedHypercubeWeight_eq_one_iff {n : ℕ} {x y : Fin n → Bool} :
    directedHypercubeWeight n x y = 1 ↔ ∃ i : Fin n, x i = false ∧ y = setCoord i true x := by
  rw [directedHypercubeWeight_def]; split_ifs with h <;> simp [h]

/-- Characterization of positive-weight directed edges in $H_n$. -/
@[simp, grind =] theorem directedHypercubeWeight_pos_iff {n : ℕ} {x y : Fin n → Bool} :
    0 < directedHypercubeWeight n x y ↔ ∃ i : Fin n, x i = false ∧ y = setCoord i true x := by
  rw [directedHypercubeWeight_def]; split_ifs with h <;> simp [h]

/-- Equivalent Hamming-distance-one and coordinatewise-order characterization of edges in $H_n$:
$w(x, y) = 1$ iff $x$ and $y$ differ in exactly one coordinate and $x \le y$. -/
theorem directedHypercubeWeight_eq_one_iff_hamming {n : ℕ} {x y : Fin n → Bool} :
    directedHypercubeWeight n x y = 1 ↔
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card = 1 ∧ x ≤ y := by
  rw [directedHypercubeWeight_eq_one_iff]
  constructor
  · rintro ⟨i, hxi, rfl⟩
    refine ⟨?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun j : Fin n ↦ x j ≠ setCoord i true x j) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hji : j = i
        · subst hji; simp [hxi]
        · simp [setCoord_of_ne _ _ hji, hji]
      rw [hfilt, Finset.card_singleton]
    · rw [show x = setCoord i false x by rw [← hxi, setCoord_eq_self]]
      simpa only [setCoord_setCoord_same] using setCoord_false_le_setCoord_true i x
  · rintro ⟨hcard, hle⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ x j ≠ y j := by rw [hi]; simp
    have hne : x i ≠ y i := (Finset.mem_filter.mp hmem).2
    have hxi : x i = false := by
      have hlei : x i ≤ y i := hle i
      cases hx : x i
      · rfl
      · cases hy : y i
        · rw [hx, hy] at hlei; exact absurd hlei (by decide)
        · exact absurd (hx.trans hy.symm) hne
    have hyi : y i = true := by
      cases hy : y i
      · exact absurd (hxi.trans hy.symm) hne
      · rfl
    refine ⟨i, hxi, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [hyi]
    · rw [setCoord_of_ne _ _ hji]
      by_contra hneq
      have hj : j ∈ Finset.univ.filter fun k : Fin n ↦ x k ≠ y k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hneq⟩
      rw [hi, Finset.mem_singleton] at hj
      exact hji hj

private lemma directedHypercubeWeight_eq_sum_out {n : ℕ} (u v : Fin n → Bool) :
    directedHypercubeWeight n u v =
      ∑ i : Fin n, if u i = false ∧ v = flipCoord i u then (1 : ℝ) else 0 := by
  by_cases h : ∃ i : Fin n, u i = false ∧ v = setCoord i true u
  · obtain ⟨i₀, hui₀, hvi₀⟩ := h
    have hvflip : v = flipCoord i₀ u := hvi₀.trans (flipCoord_eq_setCoord_true hui₀).symm
    rw [directedHypercubeWeight_eq_one_iff.mpr ⟨i₀, hui₀, hvi₀⟩, Finset.sum_eq_single i₀]
    · simp [hui₀, hvflip]
    · intro i _ hi
      have hne : v ≠ flipCoord i u :=
        fun hEq ↦ hi (flipCoord_inj_coord (hvflip.symm.trans hEq)).symm
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · rw [directedHypercubeWeight_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hnot : ¬ (u i = false ∧ v = flipCoord i u) := by
      rintro ⟨hui, hvi⟩
      exact h ⟨i, hui, hvi.trans (flipCoord_eq_setCoord_true hui)⟩
    simp [hnot]

private lemma directedHypercubeWeight_eq_sum_in {n : ℕ} (u v : Fin n → Bool) :
    directedHypercubeWeight n v u =
      ∑ i : Fin n, if u i = true ∧ v = flipCoord i u then (1 : ℝ) else 0 := by
  have hequiv : (∃ i : Fin n, v i = false ∧ u = setCoord i true v) ↔
      ∃ i : Fin n, u i = true ∧ v = flipCoord i u := by
    constructor
    · rintro ⟨i, hvi, rfl⟩
      refine ⟨i, setCoord_same i true v, ?_⟩
      ext k
      by_cases hki : k = i
      · subst hki; simp [flipCoord_same, hvi]
      · simp [flipCoord_of_ne _ hki, setCoord_of_ne _ _ hki]
    · rintro ⟨i, hui, rfl⟩
      refine ⟨i, by simp [flipCoord_same, hui], ?_⟩
      rw [setCoord_flipCoord, ← hui, setCoord_eq_self]
  by_cases h : ∃ i : Fin n, u i = true ∧ v = flipCoord i u
  · obtain ⟨i₀, hui₀, hvi₀⟩ := h
    rw [directedHypercubeWeight_eq_one_iff.mpr (hequiv.mpr ⟨i₀, hui₀, hvi₀⟩),
      Finset.sum_eq_single i₀]
    · simp [hui₀, hvi₀]
    · intro i _ hi
      have hne : v ≠ flipCoord i u := fun hEq ↦ hi (flipCoord_inj_coord (hvi₀.symm.trans hEq)).symm
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · rw [directedHypercubeWeight_def, ite_eq_right_iff.mpr (fun hp ↦ absurd (hequiv.mp hp) h)]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hnot : ¬ (u i = true ∧ v = flipCoord i u) := fun hp ↦ h ⟨i, hp⟩
    simp [hnot]

private lemma sum_directedHypercubeWeight_out_mul {n : ℕ} (u : Fin n → Bool)
    (F : (Fin n → Bool) → ℝ) :
    (∑ v : Fin n → Bool, directedHypercubeWeight n u v * F v) =
      ∑ i : Fin n, if u i = false then F (flipCoord i u) else 0 := by
  simp_rw [directedHypercubeWeight_eq_sum_out, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hu : u i = false <;> simp [hu, ite_mul]

private lemma sum_directedHypercubeWeight_in_mul {n : ℕ} (u : Fin n → Bool)
    (F : (Fin n → Bool) → ℝ) :
    (∑ v : Fin n → Bool, directedHypercubeWeight n v u * F v) =
      ∑ i : Fin n, if u i = true then F (flipCoord i u) else 0 := by
  simp_rw [directedHypercubeWeight_eq_sum_in, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hu : u i = true <;> simp [hu, ite_mul]

/-- Graph-monotonicity on the directed hypercube $H_n$ is equivalent to coordinatewise
monotonicity on $\{0, 1\}^n$. -/
theorem isGraphMonotone_directedHypercube_iff {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    IsGraphMonotone (directedHypercubeWeight n) (UniformL2.ofFn f) ↔ Monotone f := by
  rw [isGraphMonotone_iff]
  constructor
  · intro hf x y hxy
    have hstep : ∀ k : ℕ, ∀ a b : Fin n → Bool, a ≤ b →
        (Finset.univ.filter fun i : Fin n ↦ a i ≠ b i).card = k → f a ≤ f b := by
      intro k
      induction k with
      | zero =>
        intro a b _ hcard
        have hab : a = b := by
          ext i
          by_contra hne
          have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ a j ≠ b j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [Finset.card_eq_zero.mp hcard] at hmem
          exact Finset.notMem_empty i hmem
        subst hab; exact le_rfl
      | succ k ih =>
        intro a b hab hcard
        have hne_set : (Finset.univ.filter fun i : Fin n ↦ a i ≠ b i).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := hne_set
        have hnei : a i ≠ b i := (Finset.mem_filter.mp hi).2
        have hai : a i = false := by
          have hlei : a i ≤ b i := hab i
          cases ha : a i
          · rfl
          · cases hb : b i
            · rw [ha, hb] at hlei; exact absurd hlei (by decide)
            · exact absurd (ha.trans hb.symm) hnei
        have hbi : b i = true := by
          cases hb : b i
          · exact absurd (hai.trans hb.symm) hnei
          · rfl
        let z : Fin n → Bool := setCoord i true a
        have hfz : f a ≤ f z :=
          hf a z (directedHypercubeWeight_pos_iff.mpr ⟨i, hai, rfl⟩)
        have hzb : z ≤ b := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [z, hbi]
          · simp only [z, setCoord_of_ne _ _ hji]; exact hab j
        have hfilt : (Finset.univ.filter fun j : Fin n ↦ z j ≠ b j) =
            (Finset.univ.filter fun j : Fin n ↦ a j ≠ b j).erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hji : j = i
          · subst hji; simp [z, hbi]
          · simp [z, setCoord_of_ne _ _ hji, hji]
        have hcard_z : (Finset.univ.filter fun j : Fin n ↦ z j ≠ b j).card = k := by
          rw [hfilt, Finset.card_erase_of_mem hi, hcard]; omega
        exact hfz.trans (ih z b hzb hcard_z)
    exact hstep _ x y hxy rfl
  · intro hf u v huv
    obtain ⟨i, hui, rfl⟩ := directedHypercubeWeight_pos_iff.mp huv
    have hle : u ≤ setCoord i true u := by
      rw [show u = setCoord i false u by rw [← hui, setCoord_eq_self]]
      simpa only [setCoord_setCoord_same] using setCoord_false_le_setCoord_true i u
    exact hf hle

/-- The directed Dirichlet energy $\mathcal{E}^-_{H_n}(f)$ coincides with the upward boundary energy
$\mathcal{E}^-(f)$. -/
theorem dirEnergy_directedHypercube_eq_upwardEnergy {n : ℕ} (f : UniformL2 (Fin n → Bool)) :
    dirEnergy (directedHypercubeWeight n) f = upwardEnergy (fun x ↦ f x) := by
  rw [dirEnergy_eq_half_expect, upwardEnergy_def, cubeExpect_eq_sum_div, card_fin_bool_real,
    mul_div_assoc', mul_div_assoc']
  congr 1
  simp_rw [sum_directedHypercubeWeight_out_mul]
  rw [Finset.sum_comm (f := fun (u : Fin n → Bool) (i : Fin n) ↦
      if u i = false then max (f u - f (flipCoord i u)) 0 ^ 2 else 0),
    Finset.sum_comm (f := fun (u : Fin n → Bool) (i : Fin n) ↦
      min 0 (f (setCoord i true u) - f (setCoord i false u)) ^ 2),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let F : (Fin n → Bool) → ℝ := fun u ↦
    min 0 (f (setCoord i true u) - f (setCoord i false u)) ^ 2
  have hF_flip : ∀ u, F (flipCoord i u) = F u := fun u ↦ by
    simp only [F, setCoord_flipCoord]
  have hmatch : (∑ u : Fin n → Bool,
      if u i = false then max (f u - f (flipCoord i u)) 0 ^ 2 else 0) =
      ∑ u : Fin n → Bool, if u i = false then F u else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u i = false
    · simp only [hu, ↓reduceIte, F, flipCoord_eq_setCoord_true hu]
      rw [show setCoord i false u = u by rw [← hu, setCoord_eq_self], min_zero_sub_sq]
    · simp [hu]
  rw [hmatch]
  linarith [sum_filter_false_eq_half_sum i hF_flip]

end DirectedHypercube

/-! ### Coordinate-wise Decomposition of $\mathcal{L}^-_{H_n}$ and $\mathcal{E}^-_{H_n}$ -/

section CoordDecomp
variable {n : ℕ}

/-- Coordinate directed Laplacian
$(\mathcal{L}^{(i)} f)(x) = \frac{1}{2}(f(x^{\oplus i}) - f(x))
\mathbf{1}_{f(x^{i \to 0}) > f(x^{i \to 1})}$ along direction $i \in \mathrm{Fin}\,n$. -/
noncomputable def coordDirLaplacian (i : Fin n) (f : UniformL2 (Fin n → Bool)) :
    UniformL2 (Fin n → Bool) :=
  UniformL2.ofFn fun x ↦
    (1 / 2 : ℝ) * (f (flipCoord i x) - f x) *
      (if f (setCoord i true x) < f (setCoord i false x) then 1 else 0)

/-- Definitional equation for `coordDirLaplacian`. -/
lemma coordDirLaplacian_def (i : Fin n) (f : UniformL2 (Fin n → Bool)) :
    coordDirLaplacian i f = UniformL2.ofFn fun x ↦
      (1 / 2 : ℝ) * (f (flipCoord i x) - f x) *
        (if f (setCoord i true x) < f (setCoord i false x) then 1 else 0) := rfl

/-- Pointwise evaluation of `coordDirLaplacian`. -/
@[simp, grind =] theorem coordDirLaplacian_apply (i : Fin n) (f : UniformL2 (Fin n → Bool))
    (x : Fin n → Bool) :
    coordDirLaplacian i f x =
      (1 / 2 : ℝ) * (f (flipCoord i x) - f x) *
        (if f (setCoord i true x) < f (setCoord i false x) then 1 else 0) := rfl

private lemma coordDirLaplacian_apply_of_false (i : Fin n) (f : UniformL2 (Fin n → Bool))
    {x : Fin n → Bool} (hx : x i = false) :
    coordDirLaplacian i f x =
      -(1 / 2 : ℝ) * max (f (setCoord i false x) - f (setCoord i true x)) 0 := by
  have hfalse : setCoord i false x = x := by rw [← hx, setCoord_eq_self]
  rw [coordDirLaplacian_apply, flipCoord_eq_setCoord_true hx]
  rcases lt_or_ge (f (setCoord i true x)) (f (setCoord i false x)) with hlt | hge
  · simp only [hlt, ↓reduceIte, max_eq_left (sub_nonneg.mpr hlt.le)]
    rw [hfalse]; ring
  · simp only [not_lt.mpr hge, ↓reduceIte, max_eq_right (sub_nonpos.mpr hge)]; ring

private lemma coordDirLaplacian_apply_of_true (i : Fin n) (f : UniformL2 (Fin n → Bool))
    {x : Fin n → Bool} (hx : x i = true) :
    coordDirLaplacian i f x =
      (1 / 2 : ℝ) * max (f (setCoord i false x) - f (setCoord i true x)) 0 := by
  have htrue : setCoord i true x = x := by rw [← hx, setCoord_eq_self]
  rw [coordDirLaplacian_apply, flipCoord_eq_setCoord_false hx]
  rcases lt_or_ge (f (setCoord i true x)) (f (setCoord i false x)) with hlt | hge
  · simp only [hlt, ↓reduceIte, max_eq_left (sub_nonneg.mpr hlt.le)]
    rw [htrue]; ring
  · simp only [not_lt.mpr hge, ↓reduceIte, max_eq_right (sub_nonpos.mpr hge)]; ring

/-- Coordinate directed Dirichlet energy
$\mathcal{E}^{(i)}(f) = \frac{1}{4}\mathbb{E}_{x}[\min\{0, f(x^{i \to 1}) - f(x^{i \to 0})\}^2]$
along direction $i \in \mathrm{Fin}\,n$. -/
noncomputable def coordDirEnergy (i : Fin n) (f : UniformL2 (Fin n → Bool)) : ℝ :=
  (1 / 4 : ℝ) * cubeExpect (fun x ↦
    min 0 (f (setCoord i true x) - f (setCoord i false x)) ^ 2)

/-- Definitional equation for `coordDirEnergy`. -/
lemma coordDirEnergy_def (i : Fin n) (f : UniformL2 (Fin n → Bool)) :
    coordDirEnergy i f = (1 / 4 : ℝ) * cubeExpect (fun x ↦
      min 0 (f (setCoord i true x) - f (setCoord i false x)) ^ 2) := rfl

/-- Coordinate-wise decomposition of the directed hypercube Laplacian:
$\mathcal{L}^-_{H_n} f = \sum_{i=1}^n \mathcal{L}^{(i)} f$. -/
theorem dirLaplacian_directedHypercube_eq_sum (f : UniformL2 (Fin n → Bool)) :
    dirLaplacian (directedHypercubeWeight n) f = ∑ i : Fin n, coordDirLaplacian i f := by
  ext u
  rw [dirLaplacian_apply, UniformL2.sum_apply]
  have hsplit : (∑ v : Fin n → Bool,
      (-directedHypercubeWeight n u v * max (f u - f v) 0 +
        directedHypercubeWeight n v u * max (f v - f u) 0)) =
      -(∑ v : Fin n → Bool, directedHypercubeWeight n u v * max (f u - f v) 0) +
        ∑ v : Fin n → Bool, directedHypercubeWeight n v u * max (f v - f u) 0 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsplit, sum_directedHypercubeWeight_out_mul, sum_directedHypercubeWeight_in_mul,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hu : u i
  · rw [coordDirLaplacian_apply_of_false i f hu,
      show setCoord i false u = u by rw [← hu, setCoord_eq_self],
      ← flipCoord_eq_setCoord_true hu]
    simp
  · rw [coordDirLaplacian_apply_of_true i f hu,
      show setCoord i true u = u by rw [← hu, setCoord_eq_self],
      ← flipCoord_eq_setCoord_false hu]
    simp

/-- Coordinate-wise decomposition of the directed hypercube Dirichlet energy:
$\mathcal{E}^-_{H_n}(f) = \sum_{i=1}^n \mathcal{E}^{(i)}(f)$. -/
theorem dirEnergy_directedHypercube_eq_sum (f : UniformL2 (Fin n → Bool)) :
    dirEnergy (directedHypercubeWeight n) f = ∑ i : Fin n, coordDirEnergy i f := by
  rw [dirEnergy_directedHypercube_eq_upwardEnergy, upwardEnergy_def, cubeExpect_sum,
    Finset.mul_sum]
  rfl

/-- Each coordinate Laplacian term satisfies
$\|\mathcal{L}^{(i)} f\|_2^2 = \mathcal{E}^{(i)}(f)$. -/
theorem norm_coordDirLaplacian_sq_eq (i : Fin n) (f : UniformL2 (Fin n → Bool)) :
    ‖coordDirLaplacian i f‖ ^ 2 = coordDirEnergy i f := by
  rw [uniformL2_norm_sq_eq_cubeExpect, coordDirEnergy_def, ← cubeExpect_smul]
  congr 1; funext x
  cases hx : x i
  · rw [coordDirLaplacian_apply_of_false i f hx, min_zero_sub_sq]; ring
  · rw [coordDirLaplacian_apply_of_true i f hx, min_zero_sub_sq]; ring

end CoordDecomp

/-! ### Four-Point Inequality and Positive Correlation Between Coordinates -/

section PositiveCorrelation

/-- Elementary four-point inequality:
$((a - b)^+ - (c - d)^+)((a - c)^+ - (b - d)^+) \ge 0$ for all $a, b, c, d \in \mathbb{R}$. -/
theorem posPart_sub_mul_posPart_sub_nonneg (a b c d : ℝ) :
    0 ≤ (max (a - b) 0 - max (c - d) 0) * (max (a - c) 0 - max (b - d) 0) := by
  have himp : ∀ x y z w : ℝ,
      0 < max (x - y) 0 - max (z - w) 0 → 0 ≤ max (x - z) 0 - max (y - w) 0 := by
    intro x y z w h
    have hxy_pos : 0 < x - y := by
      by_contra hle
      rw [max_eq_right (not_lt.mp hle)] at h
      linarith [le_max_right (z - w) 0]
    have hxy_gt : z - w < x - y := by
      rw [max_eq_left hxy_pos.le] at h
      linarith [le_max_left (z - w) 0]
    rcases le_or_gt (y - w) 0 with hyw | hyw
    · rw [max_eq_right hyw]; linarith [le_max_right (x - z) 0]
    · rw [max_eq_left hyw.le]; linarith [le_max_left (x - z) 0]
  rcases lt_trichotomy (max (a - b) 0 - max (c - d) 0) 0 with hneg | hzero | hpos
  · have hY : max (a - c) 0 - max (b - d) 0 ≤ 0 := by
      by_contra hYpos
      linarith [himp a c b d (not_le.mp hYpos)]
    exact mul_nonneg_of_nonpos_of_nonpos hneg.le hY
  · rw [hzero, zero_mul]
  · exact mul_nonneg hpos.le (himp a b c d hpos)

private lemma sum_boolCube_squares {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (F : (Fin n → Bool) → ℝ) :
    (∑ z : Fin n → Bool, F z) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = false ∧ x j = false),
        (F x + F (setCoord i true x) + F (setCoord j true x) +
          F (setCoord i true (setCoord j true x))) := by
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x : Fin n → Bool ↦ x i = false ∧ x j = false
  let φ : (Fin n → Bool) → (Fin n → Bool) := fun z ↦ setCoord i false (setCoord j false z)
  have hmaps : ∀ z ∈ (Finset.univ : Finset (Fin n → Bool)), φ z ∈ S := fun z _ ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, φ, setCoord_same,
      setCoord_of_ne _ _ hij.symm, and_self]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hxi, hxj⟩ := (Finset.mem_filter.mp hx).2
  let x00 := x
  let x10 := setCoord i true x
  let x01 := setCoord j true x
  let x11 := setCoord i true (setCoord j true x)
  have hfib : (Finset.univ.filter fun z : Fin n → Bool ↦ φ z = x) = {x00, x10, x01, x11} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hφ
      have hz_eq : z = setCoord i (z i) (setCoord j (z j) x) := by
        ext k
        by_cases hki : k = i
        · subst hki; simp
        · by_cases hkj : k = j
          · subst hkj; simp [setCoord_of_ne _ _ hij.symm]
          · have hk := congrFun hφ k
            simp only [φ, setCoord_of_ne _ _ hki, setCoord_of_ne _ _ hkj] at hk ⊢
            exact hk
      have hsi : setCoord i false x = x := by rw [← hxi, setCoord_eq_self]
      have hsj : setCoord j false x = x := by rw [← hxj, setCoord_eq_self]
      cases hzi : z i <;> cases hzj : z j <;> rw [hz_eq, hzi, hzj]
      · left; dsimp only [x00]; rw [hsj, hsi]
      · right; right; left; dsimp only [x01]
        rw [setCoord_comm hij, hsi]
      · right; left; dsimp only [x10]; rw [hsj]
      · right; right; right; rfl
    · have hsi : setCoord i false x = x := by rw [← hxi, setCoord_eq_self]
      have hsj : setCoord j false x = x := by rw [← hxj, setCoord_eq_self]
      rintro (rfl | rfl | rfl | rfl)
      · dsimp only [φ, x00]; rw [hsj, hsi]
      · dsimp only [φ, x10]
        rw [setCoord_comm hij, setCoord_setCoord_same, hsi, hsj]
      · dsimp only [φ, x01]
        rw [setCoord_setCoord_same, hsj, hsi]
      · dsimp only [φ, x11]
        rw [setCoord_comm hij, setCoord_setCoord_same, setCoord_comm hij,
          setCoord_setCoord_same, hsi, hsj]
  have hne00_10 : x00 ≠ x10 := fun h ↦ by
    have hi := congrFun h i; simp [x00, x10, hxi] at hi
  have hne00_01 : x00 ≠ x01 := fun h ↦ by
    have hj := congrFun h j; simp [x00, x01, hxj] at hj
  have hne00_11 : x00 ≠ x11 := fun h ↦ by
    have hi := congrFun h i; simp [x00, x11, hxi] at hi
  have hne10_01 : x10 ≠ x01 := fun h ↦ by
    have hi := congrFun h i; simp [x10, x01, setCoord_of_ne _ _ hij, hxi] at hi
  have hne10_11 : x10 ≠ x11 := fun h ↦ by
    have hj := congrFun h j
    simp [x10, x11, setCoord_of_ne _ _ hij.symm, hxj] at hj
  have hne01_11 : x01 ≠ x11 := fun h ↦ by
    have hi := congrFun h i; simp [x01, x11, setCoord_of_ne _ _ hij, hxi] at hi
  rw [hfib, Finset.sum_insert (by simp [hne00_10, hne00_01, hne00_11]),
    Finset.sum_insert (by simp [hne10_01, hne10_11]),
    Finset.sum_insert (by simp [hne01_11]), Finset.sum_singleton]
  ring

/-- Positive correlation between distinct coordinate contributions to the directed hypercube
Laplacian: $\langle \mathcal{L}^{(i)} f, \mathcal{L}^{(j)} f \rangle \ge 0$ for all $i \ne j$. -/
theorem inner_coordDirLaplacian_nonneg {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (f : UniformL2 (Fin n → Bool)) :
    0 ≤ ⟪coordDirLaplacian i f, coordDirLaplacian j f⟫_ℝ := by
  rw [uniformL2_inner_eq_cubeExpect, cubeExpect_eq_sum_div]
  refine div_nonneg ?_ (by positivity)
  rw [sum_boolCube_squares hij]
  refine Finset.sum_nonneg fun x hx ↦ ?_
  obtain ⟨hxi, hxj⟩ := (Finset.mem_filter.mp hx).2
  let x00 := x
  let x10 := setCoord i true x
  let x01 := setCoord j true x
  let x11 := setCoord i true (setCoord j true x)
  have h10_i : x10 i = true := setCoord_same i true x
  have h10_j : x10 j = false := by rw [show x10 j = x j from setCoord_of_ne _ _ hij.symm, hxj]
  have h01_i : x01 i = false := by rw [show x01 i = x i from setCoord_of_ne _ _ hij, hxi]
  have h01_j : x01 j = true := setCoord_same j true x
  have h11_i : x11 i = true := setCoord_same i true _
  have h11_j : x11 j = true := by dsimp only [x11]; rw [setCoord_of_ne _ _ hij.symm, setCoord_same]
  have hs_i0_00 : setCoord i false x00 = x00 := by rw [← hxi, setCoord_eq_self]
  have hs_j0_00 : setCoord j false x00 = x00 := by rw [← hxj, setCoord_eq_self]
  have hs_i0_10 : setCoord i false x10 = x00 := by simp [x10, x00, ← hxi]
  have hs_i1_10 : setCoord i true x10 = x10 := by simp [x10]
  have hs_j0_10 : setCoord j false x10 = x10 := by rw [← h10_j, setCoord_eq_self]
  have hs_j1_10 : setCoord j true x10 = x11 := setCoord_comm hij.symm true true x
  have hs_i0_01 : setCoord i false x01 = x01 := by rw [← h01_i, setCoord_eq_self]
  have hs_j0_01 : setCoord j false x01 = x00 := by simp [x01, x00, ← hxj]
  have hs_j1_01 : setCoord j true x01 = x01 := by simp [x01]
  have hs_i0_11 : setCoord i false x11 = x01 := by
    dsimp only [x11, x01]; rw [setCoord_setCoord_same, setCoord_comm hij, ← hxi, setCoord_eq_self]
  have hs_i1_11 : setCoord i true x11 = x11 := by simp [x11]
  have hs_j0_11 : setCoord j false x11 = x10 := by
    rw [show x11 = setCoord j true x10 from hs_j1_10.symm]
    simp [x10, ← h10_j]
  have hs_j1_11 : setCoord j true x11 = x11 := by rw [← h11_j, setCoord_eq_self]
  change 0 ≤ coordDirLaplacian i f x00 * coordDirLaplacian j f x00 +
      coordDirLaplacian i f x10 * coordDirLaplacian j f x10 +
      coordDirLaplacian i f x01 * coordDirLaplacian j f x01 +
      coordDirLaplacian i f x11 * coordDirLaplacian j f x11
  rw [coordDirLaplacian_apply_of_false i f hxi, coordDirLaplacian_apply_of_false j f hxj,
    coordDirLaplacian_apply_of_true i f h10_i, coordDirLaplacian_apply_of_false j f h10_j,
    coordDirLaplacian_apply_of_false i f h01_i, coordDirLaplacian_apply_of_true j f h01_j,
    coordDirLaplacian_apply_of_true i f h11_i, coordDirLaplacian_apply_of_true j f h11_j,
    hs_i0_00, hs_j0_00, hs_i0_10, hs_i1_10, hs_j0_10, hs_j1_10,
    hs_i0_01, hs_j0_01, hs_j1_01, hs_i0_11, hs_i1_11, hs_j0_11, hs_j1_11]
  have hfact :
      (-(1 / 2 : ℝ) * max (f x00 - f x10) 0) * (-(1 / 2 : ℝ) * max (f x00 - f x01) 0) +
        ((1 / 2 : ℝ) * max (f x00 - f x10) 0) * (-(1 / 2 : ℝ) * max (f x10 - f x11) 0) +
        (-(1 / 2 : ℝ) * max (f x01 - f x11) 0) * ((1 / 2 : ℝ) * max (f x00 - f x01) 0) +
        ((1 / 2 : ℝ) * max (f x01 - f x11) 0) * ((1 / 2 : ℝ) * max (f x10 - f x11) 0) =
      (1 / 4 : ℝ) * ((max (f x00 - f x10) 0 - max (f x01 - f x11) 0) *
        (max (f x00 - f x01) 0 - max (f x10 - f x11) 0)) := by ring
  rw [hfact]
  exact mul_nonneg (by norm_num)
    (posPart_sub_mul_posPart_sub_nonneg (f x00) (f x10) (f x01) (f x11))

end PositiveCorrelation

/-! ### Dynamical Spectral Gap of $H_n$ and Directed Poincaré Inequalities -/

section SpectralGapAndPoincare

/-- On the directed hypercube $H_n$, every $f \in L^2(\{0, 1\}^n)$ satisfies
$\mathcal{E}^-_{H_n}(f) \le \|\mathcal{L}^-_{H_n} f\|_2^2$. -/
theorem dirEnergy_le_norm_dirLaplacian_sq_directedHypercube {n : ℕ}
    (f : UniformL2 (Fin n → Bool)) :
    dirEnergy (directedHypercubeWeight n) f ≤
      ‖dirLaplacian (directedHypercubeWeight n) f‖ ^ 2 := by
  rw [dirLaplacian_directedHypercube_eq_sum, ← real_inner_self_eq_norm_sq, sum_inner,
    dirEnergy_directedHypercube_eq_sum]
  have hnn : ∀ i j : Fin n, 0 ≤ ⟪coordDirLaplacian i f, coordDirLaplacian j f⟫_ℝ := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact real_inner_self_nonneg
    · exact inner_coordDirLaplacian_nonneg hij f
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [inner_sum, ← norm_coordDirLaplacian_sq_eq, ← real_inner_self_eq_norm_sq]
  exact Finset.single_le_sum (fun j _ ↦ hnn i j) (Finset.mem_univ i)

/-- Universal lower bound $1 \le \lambda^-(H_n)$ for every dimension $n \in \mathbb{N}$. -/
theorem one_le_dynSpectralGap_directedHypercube (n : ℕ) :
    (1 : ℝ≥0∞) ≤ dynSpectralGap (directedHypercubeWeight n) := by
  rw [dynSpectralGap_def]
  refine le_sInf ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [Set.mem_ofPred_eq] at hf
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    ((one_le_div hf).mpr (dirEnergy_le_norm_dirLaplacian_sq_directedHypercube f))

/-- Exact dynamical spectral gap $\lambda^-(H_n) = 1$ of the unweighted directed hypercube in
dimension $n > 0$. -/
theorem dynSpectralGap_directedHypercube {n : ℕ} (hn : 0 < n) :
    dynSpectralGap (directedHypercubeWeight n) = 1 := by
  refine le_antisymm ?_ (one_le_dynSpectralGap_directedHypercube n)
  let i₀ : Fin n := ⟨0, hn⟩
  let g : UniformL2 (Fin n → Bool) :=
    UniformL2.ofFn fun x ↦ -(if x i₀ then (1 : ℝ) else 0)
  have hE_ne : ∀ i : Fin n, i ≠ i₀ → coordDirEnergy i g = 0 := fun i hi ↦ by
    rw [coordDirEnergy_def]
    have hzero : (fun x : Fin n → Bool ↦
        min 0 (g (setCoord i true x) - g (setCoord i false x)) ^ 2) = 0 := by
      ext x
      simp [g, setCoord_of_ne _ _ hi.symm]
    rw [hzero, cubeExpect_zero, mul_zero]
  have hE_i0 : coordDirEnergy i₀ g = 1 / 4 := by
    rw [coordDirEnergy_def]
    have hone : (fun x : Fin n → Bool ↦
        min 0 (g (setCoord i₀ true x) - g (setCoord i₀ false x)) ^ 2) = fun _ ↦ 1 := by
      ext x; simp [g]
    rw [hone, cubeExpect_const, mul_one]
  have hE_g : dirEnergy (directedHypercubeWeight n) g = 1 / 4 := by
    rw [dirEnergy_directedHypercube_eq_sum, Finset.sum_eq_single i₀
      (fun i _ hi ↦ hE_ne i hi) (fun hi ↦ absurd (Finset.mem_univ i₀) hi), hE_i0]
  have hL_ne : ∀ i : Fin n, i ≠ i₀ → coordDirLaplacian i g = 0 := fun i hi ↦ by
    ext x
    simp [coordDirLaplacian_apply, g, setCoord_of_ne _ _ hi.symm]
  have hL_g : dirLaplacian (directedHypercubeWeight n) g = coordDirLaplacian i₀ g := by
    rw [dirLaplacian_directedHypercube_eq_sum, Finset.sum_eq_single i₀
      (fun i _ hi ↦ hL_ne i hi) (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
  have hnorm_g : ‖dirLaplacian (directedHypercubeWeight n) g‖ ^ 2 = 1 / 4 := by
    rw [hL_g, norm_coordDirLaplacian_sq_eq, hE_i0]
  have hmem : ENNReal.ofReal
      (‖dirLaplacian (directedHypercubeWeight n) g‖ ^ 2 /
        dirEnergy (directedHypercubeWeight n) g) ∈
      (fun f : UniformL2 (Fin n → Bool) ↦
        ENNReal.ofReal (‖dirLaplacian (directedHypercubeWeight n) f‖ ^ 2 /
          dirEnergy (directedHypercubeWeight n) f)) ''
        {f : UniformL2 (Fin n → Bool) | 0 < dirEnergy (directedHypercubeWeight n) f} :=
    ⟨g, by rw [Set.mem_ofPred_eq, hE_g]; norm_num, rfl⟩
  have hle := sInf_le hmem
  rw [← dynSpectralGap_def, hnorm_g, hE_g, div_self (by norm_num), ENNReal.ofReal_one] at hle
  exact hle

/-- The $L^2$ distance to monotonicity is bounded above by the distance to the directed heat-flow
equilibrium $P_\infty f$ on $H_n$. -/
theorem distToMono_sq_le_norm_sub_monotoneEquilibrium_sq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    distToMono f ^ 2 ≤
      ‖UniformL2.ofFn f -
        monotoneEquilibrium (directedHypercubeWeight n) (UniformL2.ofFn f)‖ ^ 2 := by
  let g : (Fin n → Bool) → ℝ :=
    fun x ↦ monotoneEquilibrium (directedHypercubeWeight n) (UniformL2.ofFn f) x
  have hg_eq : UniformL2.ofFn g =
      monotoneEquilibrium (directedHypercubeWeight n) (UniformL2.ofFn f) := by
    ext x; rfl
  have hg_mono : Monotone g := by
    rw [← isGraphMonotone_directedHypercube_iff, hg_eq]
    exact isGraphMonotone_monotoneEquilibrium (directedHypercubeWeight_nonneg n) (UniformL2.ofFn f)
  have hle := pow_le_pow_left₀ (distToMono_nonneg f) (distToMono_le_of_monotone f hg_mono) 2
  rw [Real.sq_sqrt (cubeExpect_nonneg fun _ ↦ sq_nonneg _)] at hle
  refine hle.trans_eq ?_
  rw [uniformL2_norm_sq_eq_cubeExpect]
  rfl

/-- Heat-flow refinement of the directed Poincaré inequality on the hypercube:
$\|f - P_\infty f\|_2^2 \le \mathcal{E}^-(f)$. -/
theorem norm_sub_monotoneEquilibrium_sq_le_upwardEnergy {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ‖UniformL2.ofFn f - monotoneEquilibrium (directedHypercubeWeight n) (UniformL2.ofFn f)‖ ^ 2 ≤
      upwardEnergy f := by
  have hpoinc := norm_sub_monotoneEquilibrium_sq_le_inv_toReal
    (directedHypercubeWeight_nonneg n) (UniformL2.ofFn f)
  have hinv_le : (dynSpectralGap (directedHypercubeWeight n))⁻¹ ≤ (1 : ℝ≥0∞) := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr (one_le_dynSpectralGap_directedHypercube n)
  have htoReal_le : ((dynSpectralGap (directedHypercubeWeight n))⁻¹).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hinv_le
  have hE_nn : 0 ≤ dirEnergy (directedHypercubeWeight n) (UniformL2.ofFn f) :=
    dirEnergy_nonneg (directedHypercubeWeight_nonneg n) (UniformL2.ofFn f)
  have hE_eq : dirEnergy (directedHypercubeWeight n) (UniformL2.ofFn f) = upwardEnergy f :=
    dirEnergy_directedHypercube_eq_upwardEnergy (UniformL2.ofFn f)
  calc ‖UniformL2.ofFn f -
          monotoneEquilibrium (directedHypercubeWeight n) (UniformL2.ofFn f)‖ ^ 2
      ≤ ((dynSpectralGap (directedHypercubeWeight n))⁻¹).toReal *
          dirEnergy (directedHypercubeWeight n) (UniformL2.ofFn f) := hpoinc
    _ ≤ 1 * dirEnergy (directedHypercubeWeight n) (UniformL2.ofFn f) :=
        mul_le_mul_of_nonneg_right htoReal_le hE_nn
    _ = upwardEnergy f := by rw [one_mul, hE_eq]

/-- Directed $L^2$-Poincaré inequality on the Boolean hypercube:
$\mathrm{dist}_2^{\mathrm{mono}}(f)^2 \le \mathcal{E}^-(f)$ for all
$f : \{0, 1\}^n \to \mathbb{R}$. -/
theorem distToMono_sq_le_upwardEnergy {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    distToMono f ^ 2 ≤ upwardEnergy f :=
  (distToMono_sq_le_norm_sub_monotoneEquilibrium_sq f).trans
    (norm_sub_monotoneEquilibrium_sq_le_upwardEnergy f)

/-! ### Reverse Directed Poincaré Inequality on the Hypercube -/

/-- Every vertex of the directed hypercube $H_n$ has total weighted degree $n$, so
$d_w(H_n) = n$. -/
theorem maxTotalWeightedDeg_directedHypercube (n : ℕ) :
    maxTotalWeightedDeg (directedHypercubeWeight n) = (n : ℝ) := by
  have hdeg : ∀ u : Fin n → Bool,
      (∑ v : Fin n → Bool, (directedHypercubeWeight n u v + directedHypercubeWeight n v u)) =
        (n : ℝ) := fun u ↦ by
    rw [Finset.sum_add_distrib]
    have hout : (∑ v : Fin n → Bool, directedHypercubeWeight n u v) =
        ∑ i : Fin n, if u i = false then (1 : ℝ) else 0 := by
      simpa only [mul_one] using sum_directedHypercubeWeight_out_mul u (fun _ ↦ (1 : ℝ))
    have hin : (∑ v : Fin n → Bool, directedHypercubeWeight n v u) =
        ∑ i : Fin n, if u i = true then (1 : ℝ) else 0 := by
      simpa only [mul_one] using sum_directedHypercubeWeight_in_mul u (fun _ ↦ (1 : ℝ))
    rw [hout, hin, ← Finset.sum_add_distrib]
    have hone : (∑ i : Fin n,
        ((if u i = false then (1 : ℝ) else 0) + (if u i = true then (1 : ℝ) else 0))) =
        ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by cases hu : u i <;> simp
    rw [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [maxTotalWeightedDeg_def]
  refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ (hdeg u).le) ?_
  let u₀ : Fin n → Bool := fun _ ↦ false
  exact (hdeg u₀).symm.le.trans (Finset.le_sup'
    (fun u : Fin n → Bool ↦ ∑ v : Fin n → Bool,
      (directedHypercubeWeight n u v + directedHypercubeWeight n v u))
    (Finset.mem_univ u₀))

/-- Multiplicative reverse directed Poincaré inequality on the hypercube:
$\mathcal{E}^-(f) \le n \cdot \mathrm{dist}_2^{\mathrm{mono}}(f)^2$. -/
theorem upwardEnergy_le_mul_distToMono_sq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    upwardEnergy f ≤ (n : ℝ) * distToMono f ^ 2 := by
  obtain ⟨g, hg_mono, hdist⟩ := exists_monotone_eq_distToMono f
  have hg_graph : IsGraphMonotone (directedHypercubeWeight n) (UniformL2.ofFn g) :=
    (isGraphMonotone_directedHypercube_iff g).mpr hg_mono
  have hrev := dirEnergy_le_maxTotalWeightedDeg_mul_norm_sub_sq
    (directedHypercubeWeight_nonneg n) (UniformL2.ofFn f) hg_graph
  rw [dirEnergy_directedHypercube_eq_upwardEnergy, maxTotalWeightedDeg_directedHypercube] at hrev
  have hnorm : ‖UniformL2.ofFn f - UniformL2.ofFn g‖ ^ 2 = distToMono f ^ 2 := by
    rw [uniformL2_norm_sq_eq_cubeExpect, ← hdist,
      Real.sq_sqrt (cubeExpect_nonneg fun _ ↦ sq_nonneg _)]
    rfl
  simpa only [UniformL2.ofFn_apply, hnorm] using hrev

/-- Reverse directed Poincaré inequality on the hypercube for $n > 0$:
$\frac{1}{n} \mathcal{E}^-(f) \le \mathrm{dist}_2^{\mathrm{mono}}(f)^2$. -/
theorem inv_mul_upwardEnergy_le_distToMono_sq {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → ℝ) :
    (1 / (n : ℝ)) * upwardEnergy f ≤ distToMono f ^ 2 := by
  rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
  exact upwardEnergy_le_mul_distToMono_sq f

end SpectralGapAndPoincare

end Papers.arxiv_2505_02685
